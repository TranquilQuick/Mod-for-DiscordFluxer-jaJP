import discord
import aiohttp
from discord.ext import tasks
from discord import app_commands
import os
import re
import random
import asyncio
import copy
from contextlib import closing
import json
import sqlite3
from collections import defaultdict, deque
from datetime import datetime, timedelta, timezone
from threading import Lock
from dotenv import load_dotenv
from url_checker import (
    check_urls_with_filter,
    ensure_filter_updated,
    filter_needs_update,
)
from profanity_filter import contains_profanity
import toml

load_dotenv()

TOKEN = os.getenv('DISCORD_TOKEN')
BLOCKED_GUILD_NAME_SUBSTRINGS = tuple(
    value.strip().casefold()
    for value in os.getenv('BLOCKED_GUILD_NAME_SUBSTRINGS', '').split(',')
    if value.strip()
)

intents = discord.Intents.default()
intents.message_content = True
intents.guilds = True
intents.members = True

class RequestRateLimiter:
    def __init__(self, requests_per_second: int):
        self.interval = 1 / requests_per_second
        self._next_request = 0.0
        self._lock = None

    async def acquire(self):
        if self._lock is None:
            self._lock = asyncio.Lock()

        async with self._lock:
            loop = asyncio.get_running_loop()
            delay = self._next_request - loop.time()
            if delay > 0:
                await asyncio.sleep(delay)
            self._next_request = loop.time() + self.interval

discord_api_rate_limiter = RequestRateLimiter(requests_per_second=40)
malware_filter_refresh_task = None

async def limit_discord_api_requests(session, trace_config_ctx, params):
    await discord_api_rate_limiter.acquire()

discord_http_trace = aiohttp.TraceConfig()
discord_http_trace.on_request_start.append(limit_discord_api_requests)

class NostraNordClient(discord.Client):
    def __init__(self):
        super().__init__(intents=intents, http_trace=discord_http_trace)
        self.tree = app_commands.CommandTree(self)

bot = NostraNordClient()

WHITELIST_FILE = 'invite_whitelist.toml'
MODLOG_FILE = 'mod_log.toml'
MODLOG_DATABASE_FILE = 'mod_log.sqlite3'
VERIFY_CONFIG_FILE = 'verify_config.toml'
PROFANITY_DISABLED_FILE = 'profanity_disabled.toml'
ANTINUKE_CONFIG_FILE = 'antinuke_config.toml'
ANTINUKE_DELETE_WINDOW = timedelta(seconds=10)
ANTINUKE_KICK_COOLDOWN = timedelta(hours=1)
ANTINUKE_AUDIT_RETRIES = 4
ANTINUKE_AUDIT_RETRY_DELAY = 0.3

invite_whitelist_channels = defaultdict(set)
antinuke_allowed_bots = defaultdict(set)
antinuke_delete_events = defaultdict(dict)
antinuke_kick_cooldowns = {}
antinuke_config_loaded = False
antinuke_lock = asyncio.Lock()
user_message_counts = defaultdict(lambda: defaultdict(deque))
user_message_times = defaultdict(deque)
violation_tracker = defaultdict(lambda: defaultdict(lambda: {
    'count': 0,
    'last_violation': None,
    'punishment_expires_at': None,
    'violations': [],
}))

verify_configs = {}
profanity_disabled_guilds = set()
verify_cooldowns = defaultdict(float)

VERIFY_COOLDOWN_SECONDS = 30
VERIFY_TIME_LIMIT = 60
VERIFY_PANEL_CUSTOM_ID = 'botname_verify_panel_start'
VERIFY_PANEL_TITLE = 'サーバー認証'
VERIFY_PANEL_BODY = '下のボタンを押して、簡単な数学の問題に回答し認証を完了してください。'

RAID_JOIN_THRESHOLD = 5
RAID_JOIN_WINDOW_SECONDS = 10
RAID_NEW_ACCOUNT_MINUTES = 10
RAID_MODE_DURATION_MINUTES = 15

recent_joins = defaultdict(list)
raid_mode_guilds = {}

COMMAND_COOLDOWN_USES = 3
COMMAND_COOLDOWN_SECONDS = 10
FIRST_VIOLATION_TIMEOUT = timedelta(hours=1)
SECOND_VIOLATION_TIMEOUT = timedelta(days=1)
MODLOG_RETENTION = timedelta(days=2)
modlog_initialized = False
startup_initialized = False
modlog_write_lock = Lock()
modlog_async_lock = asyncio.Lock()

def _connect_modlog_database():
    connection = sqlite3.connect(MODLOG_DATABASE_FILE, timeout=30)
    connection.execute('PRAGMA journal_mode = WAL')
    connection.execute('''
        CREATE TABLE IF NOT EXISTS violations (
            guild_id INTEGER NOT NULL,
            user_id INTEGER NOT NULL,
            count INTEGER NOT NULL,
            last_violation TEXT,
            punishment_expires_at TEXT,
            violations_json TEXT NOT NULL,
            PRIMARY KEY (guild_id, user_id)
        )
    ''')
    connection.execute('''
        CREATE TABLE IF NOT EXISTS metadata (
            key TEXT PRIMARY KEY,
            value TEXT NOT NULL
        )
    ''')
    return connection

def parse_modlog_time(value):
    if not value:
        return None
    try:
        parsed = datetime.fromisoformat(value)
        if parsed.tzinfo is not None:
            parsed = parsed.astimezone().replace(tzinfo=None)
        return parsed
    except (TypeError, ValueError):
        return None

def load_modlog():
    global violation_tracker
    violation_tracker = defaultdict(lambda: defaultdict(lambda: {
        'count': 0,
        'last_violation': None,
        'punishment_expires_at': None,
        'violations': [],
    }))
    changed = False
    now = datetime.now()
    try:
        with closing(_connect_modlog_database()) as connection, connection:
            migration_done = connection.execute(
                "SELECT 1 FROM metadata WHERE key = 'toml_migration_done'"
            ).fetchone() is not None

            if not migration_done:
                if os.path.exists(MODLOG_FILE):
                    with open(MODLOG_FILE, 'r', encoding='utf-8') as f:
                        data = toml.load(f)
                    for guild_id, users in data.items():
                        for user_id, info in users.items():
                            last_violation = info.get('last_violation')
                            if not last_violation and info.get('violations'):
                                last_violation = info['violations'][-1].get('time')
                            last_time = parse_modlog_time(last_violation)
                            if last_time is None or now - last_time >= MODLOG_RETENTION:
                                changed = True
                                continue

                            count = int(info.get('count', 0))
                            punishment_expires_at = info.get('punishment_expires_at')
                            if not punishment_expires_at and count in (1, 2):
                                duration = FIRST_VIOLATION_TIMEOUT if count == 1 else SECOND_VIOLATION_TIMEOUT
                                punishment_expires_at = (last_time + duration).isoformat()
                                changed = True

                            violation_tracker[int(guild_id)][int(user_id)] = {
                                'count': count,
                                'last_violation': last_violation,
                                'punishment_expires_at': punishment_expires_at,
                                'violations': info.get('violations', []),
                            }
                    snapshot = _create_modlog_snapshot()
                    _write_modlog_snapshot(snapshot)
                connection.execute(
                    "INSERT OR REPLACE INTO metadata (key, value) VALUES ('toml_migration_done', '1')"
                )
                return
            else:
                rows = connection.execute('''
                    SELECT guild_id, user_id, count, last_violation,
                           punishment_expires_at, violations_json
                    FROM violations
                ''').fetchall()
                for guild_id, user_id, count, last_violation, expires_at, violations_json in rows:
                    last_time = parse_modlog_time(last_violation)
                    if last_time is None or now - last_time >= MODLOG_RETENTION:
                        connection.execute(
                            'DELETE FROM violations WHERE guild_id = ? AND user_id = ?',
                            (guild_id, user_id),
                        )
                        changed = True
                        continue
                    if not expires_at and count in (1, 2):
                        duration = FIRST_VIOLATION_TIMEOUT if count == 1 else SECOND_VIOLATION_TIMEOUT
                        expires_at = (last_time + duration).isoformat()
                        changed = True
                    violation_tracker[guild_id][user_id] = {
                        'count': count,
                        'last_violation': last_violation,
                        'punishment_expires_at': expires_at,
                        'violations': json.loads(violations_json),
                    }
    except Exception as e:
        print(f"モデレーションログ読み込みエラー: {e}")
        return

    if changed:
        save_modlog()

async def resume_pending_timeouts():
    now = datetime.now()
    changed = False
    for guild_id, users in list(violation_tracker.items()):
        guild = bot.get_guild(guild_id)
        if guild is None:
            continue
        for user_id, info in list(users.items()):
            expires_at = parse_modlog_time(info.get('punishment_expires_at'))
            if expires_at is None:
                continue
            remaining = expires_at - now
            if remaining.total_seconds() <= 0:
                info['punishment_expires_at'] = None
                changed = True
                continue

            member = guild.get_member(user_id)
            if member is None:
                try:
                    member = await guild.fetch_member(user_id)
                except (discord.NotFound, discord.Forbidden, discord.HTTPException):
                    continue
            try:
                await member.timeout(remaining, reason='Bot再起動後に処罰ログからタイムアウトを再開')
                print(f"{member} のタイムアウトを残り {remaining} で再開しました")
            except (discord.Forbidden, discord.HTTPException) as e:
                print(f"{member} のタイムアウト再開に失敗しました: {e}")

    if changed:
        await persist_modlog()
def _create_modlog_snapshot():

    data = {}
    for guild_id, users in violation_tracker.items():
        data[str(guild_id)] = {}
        for user_id, info in users.items():
            entry = {
                'count': info['count'],
                'violations': copy.deepcopy(info.get('violations', [])),
            }
            if info.get('last_violation') is not None:
                entry['last_violation'] = info['last_violation']
            if info.get('punishment_expires_at') is not None:
                entry['punishment_expires_at'] = info['punishment_expires_at']
            data[str(guild_id)][str(user_id)] = entry
    return data

def _write_modlog_snapshot(data):

    with modlog_write_lock:
        with closing(_connect_modlog_database()) as connection, connection:
            connection.execute('DELETE FROM violations')
            rows = []
            for guild_id, users in data.items():
                for user_id, info in users.items():
                    rows.append((
                        int(guild_id),
                        int(user_id),
                        info['count'],
                        info.get('last_violation'),
                        info.get('punishment_expires_at'),
                        json.dumps(info.get('violations', []), ensure_ascii=False),
                    ))
            connection.executemany('''
                INSERT INTO violations (
                    guild_id, user_id, count, last_violation,
                    punishment_expires_at, violations_json
                ) VALUES (?, ?, ?, ?, ?, ?)
            ''', rows)

def save_modlog(snapshot=None):

    try:
        _write_modlog_snapshot(snapshot if snapshot is not None else _create_modlog_snapshot())
    except Exception as e:
        print(f"モデレーションログ保存エラー: {e}")

async def persist_modlog():

    async with modlog_async_lock:
        snapshot = _create_modlog_snapshot()
        await asyncio.to_thread(save_modlog, snapshot)

def parse_antinuke_time(value):
    try:
        parsed = datetime.fromisoformat(value)
    except (TypeError, ValueError):
        return None
    if parsed.tzinfo is None:
        return parsed.replace(tzinfo=timezone.utc)
    return parsed.astimezone(timezone.utc)

def load_antinuke_config():
    antinuke_allowed_bots.clear()
    antinuke_kick_cooldowns.clear()
    if not os.path.exists(ANTINUKE_CONFIG_FILE):
        return
    try:
        with open(ANTINUKE_CONFIG_FILE, 'r', encoding='utf-8') as f:
            data = toml.load(f)
        now = discord.utils.utcnow()
        for guild_id, settings in data.items():
            antinuke_allowed_bots[int(guild_id)] = {int(bot_id) for bot_id in settings.get('allowed_bots', [])}
            for bot_id, expires_at in settings.get('kick_cooldowns', {}).items():
                expiry = parse_antinuke_time(expires_at)
                if expiry and expiry > now:
                    antinuke_kick_cooldowns[(int(guild_id), int(bot_id))] = expiry
    except Exception as e:
        print(f"アンチヌーク設定読み込みエラー: {e}")

def _create_antinuke_config_snapshot():
    data = {}
    guild_ids = set(antinuke_allowed_bots)
    guild_ids.update(guild_id for guild_id, _ in antinuke_kick_cooldowns)
    for guild_id in guild_ids:
        settings = {}
        allowed_bots = sorted(antinuke_allowed_bots.get(guild_id, set()))
        if allowed_bots:
            settings['allowed_bots'] = allowed_bots
        cooldowns = {
            str(bot_id): expiry.isoformat()
            for (cooldown_guild_id, bot_id), expiry in antinuke_kick_cooldowns.items()
            if cooldown_guild_id == guild_id
        }
        if cooldowns:
            settings['kick_cooldowns'] = cooldowns
        if settings:
            data[str(guild_id)] = settings
    return data

def save_antinuke_config(snapshot):
    try:
        with open(ANTINUKE_CONFIG_FILE, 'w', encoding='utf-8') as f:
            toml.dump(snapshot, f)
    except Exception as e:
        print(f"アンチヌーク設定保存エラー: {e}")

async def persist_antinuke_config():
    async with antinuke_lock:
        snapshot = _create_antinuke_config_snapshot()
        await asyncio.to_thread(save_antinuke_config, snapshot)
async def find_channel_delete_audit_entry(channel):
    guild = channel.guild
    for attempt in range(ANTINUKE_AUDIT_RETRIES):
        try:
            async for entry in guild.audit_logs(limit=25, action=discord.AuditLogAction.channel_delete):
                target = entry.target
                if target is not None and target.id == channel.id:
                    return entry
        except (discord.Forbidden, discord.HTTPException):
            return None
        if attempt + 1 < ANTINUKE_AUDIT_RETRIES:
            await asyncio.sleep(ANTINUKE_AUDIT_RETRY_DELAY)
    return None

async def notify_antinuke_kick(guild, kicked_bot):
    bot_member = guild.me
    if bot_member is None:
        return
    candidates = [guild.system_channel] if guild.system_channel else []
    candidates.extend(channel for channel in guild.text_channels if channel not in candidates)
    for channel in candidates:
        permissions = channel.permissions_for(bot_member)
        if not (permissions.view_channel and permissions.send_messages):
            continue
        embed = build_embed(
            f'短時間にチャンネルを複数削除したため、Bot {kicked_bot.mention} をサーバーからキックしました。',
            title='🛡️ アンチヌーク検知',
            color=EMBED_COLOR_WARNING,
        )
        try:
            await channel.send(embed=embed)
            return
        except (discord.Forbidden, discord.HTTPException):
            continue

async def handle_antinuke_channel_delete(channel, audit_entry):
    guild = channel.guild
    actor = audit_entry.user
    if actor is None or not actor.bot or (bot.user and actor.id == bot.user.id):
        return
    if actor.id in antinuke_allowed_bots.get(guild.id, set()):
        return

    occurred_at = audit_entry.created_at.astimezone(timezone.utc)
    now = discord.utils.utcnow()
    key = (guild.id, actor.id)
    should_kick = False
    async with antinuke_lock:
        cooldown_until = antinuke_kick_cooldowns.get(key)
        if cooldown_until and cooldown_until > now:
            return
        if cooldown_until:
            antinuke_kick_cooldowns.pop(key, None)

        for event_key, cached_events in list(antinuke_delete_events.items()):
            if event_key[0] != guild.id:
                continue
            cached_events = {
                deleted_channel_id: event_time
                for deleted_channel_id, event_time in cached_events.items()
                if abs((occurred_at - event_time).total_seconds()) <= ANTINUKE_DELETE_WINDOW.total_seconds()
            }
            if cached_events:
                antinuke_delete_events[event_key] = cached_events
            else:
                antinuke_delete_events.pop(event_key, None)
        events = antinuke_delete_events[key]
        events[channel.id] = occurred_at
        if len(events) >= 2:
            antinuke_kick_cooldowns[key] = now + ANTINUKE_KICK_COOLDOWN
            antinuke_delete_events.pop(key, None)
            should_kick = True
            snapshot = _create_antinuke_config_snapshot()
            await asyncio.to_thread(save_antinuke_config, snapshot)

    if not should_kick:
        return
    try:
        await guild.kick(actor, reason='アンチヌーク: 10秒以内にチャンネルを2つ削除')
    except (discord.Forbidden, discord.HTTPException):
        return
    await notify_antinuke_kick(guild, actor)

@bot.event
async def on_guild_channel_delete(channel):
    audit_entry = await find_channel_delete_audit_entry(channel)
    if audit_entry is None:
        return
    await handle_antinuke_channel_delete(channel, audit_entry)
def load_whitelist():

    global invite_whitelist_channels
    try:
        if os.path.exists(WHITELIST_FILE):
            with open(WHITELIST_FILE, 'r', encoding='utf-8') as f:
                data = toml.load(f)
                invite_whitelist_channels = defaultdict(set)
                for guild_id, channels in data.items():
                    invite_whitelist_channels[int(guild_id)] = set(channels)
    except Exception as e:
        print(f"ホワイトリスト読み込みエラー: {e}")

def save_whitelist():

    try:
        data = {str(guild_id): list(channels) for guild_id, channels in invite_whitelist_channels.items()}
        with open(WHITELIST_FILE, 'w', encoding='utf-8') as f:
            toml.dump(data, f)
    except Exception as e:
        print(f"ホワイトリスト保存エラー: {e}")

def load_verify_config():

    global verify_configs
    try:
        if os.path.exists(VERIFY_CONFIG_FILE):
            with open(VERIFY_CONFIG_FILE, 'r', encoding='utf-8') as f:
                verify_configs = toml.load(f)
    except Exception as e:
        print(f"認証設定読み込みエラー: {e}")

def save_verify_config():

    try:
        with open(VERIFY_CONFIG_FILE, 'w', encoding='utf-8') as f:
            toml.dump(verify_configs, f)
    except Exception as e:
        print(f"認証設定保存エラー: {e}")

def load_profanity_settings():

    global profanity_disabled_guilds
    try:
        if os.path.exists(PROFANITY_DISABLED_FILE):
            with open(PROFANITY_DISABLED_FILE, 'r', encoding='utf-8') as f:
                data = toml.load(f)
                profanity_disabled_guilds = {int(guild_id) for guild_id in data.get('disabled_guilds', [])}
    except Exception as e:
        print(f"不適切語フィルター設定読み込みエラー: {e}")

def save_profanity_settings():

    try:
        data = {'disabled_guilds': sorted(profanity_disabled_guilds)}
        with open(PROFANITY_DISABLED_FILE, 'w', encoding='utf-8') as f:
            toml.dump(data, f)
    except Exception as e:
        print(f"不適切語フィルター設定保存エラー: {e}")

EMBED_COLOR_SUCCESS = discord.Color.green()
EMBED_COLOR_ERROR = discord.Color.red()
EMBED_COLOR_WARNING = discord.Color.orange()
EMBED_COLOR_INFO = discord.Color.blurple()

def build_embed(description: str, *, title: str = None, color: discord.Color = EMBED_COLOR_INFO) -> discord.Embed:
    embed = discord.Embed(description=description, color=color)
    if title:
        embed.title = title
    return embed

SHORTLINK_DOMAINS_FILE = 'shortlink_domains.txt'
SHORTLINK_DOMAINS = frozenset()

def load_shortlink_domains():

    global SHORTLINK_DOMAINS
    try:
        with open(SHORTLINK_DOMAINS_FILE, 'r', encoding='utf-8') as f:
            SHORTLINK_DOMAINS = frozenset(
                line.split('#', 1)[0].strip().lower().rstrip('.')
                for line in f
                if line.split('#', 1)[0].strip()
            )
        print(f"短縮リンクドメインを {len(SHORTLINK_DOMAINS)} 件読み込みました")
    except OSError as e:
        SHORTLINK_DOMAINS = frozenset()
        print(f"短縮リンクドメインリスト読み込みエラー: {e}")

@bot.event
async def on_ready():
    print(f'{bot.user} としてログインしました')

    global modlog_initialized, antinuke_config_loaded, startup_initialized
    if startup_initialized:
        return

    load_whitelist()
    if not antinuke_config_loaded:
        load_antinuke_config()
        antinuke_config_loaded = True
    if not modlog_initialized:
        load_modlog()
        await resume_pending_timeouts()
        modlog_initialized = True
    load_verify_config()
    load_profanity_settings()
    load_shortlink_domains()
    await asyncio.to_thread(ensure_filter_updated)

    bot.add_view(VerifyPanelView())

    try:
        await bot.tree.sync()
    except Exception as e:
        print(f"スラッシュコマンドの同期に失敗: {e}")

    async def setup_guild(guild):
        await disable_external_apps_permissions(guild)
        await setup_token_automod_rule(guild)

    setup_results = await asyncio.gather(
        *(setup_guild(guild) for guild in bot.guilds), return_exceptions=True
    )
    for guild, result in zip(bot.guilds, setup_results):
        if isinstance(result, Exception):
            print(f'サーバー {guild.name} の初期設定に失敗しました: {result}')

    if not cleanup_spam_tracking.is_running():
        cleanup_spam_tracking.start()

    if not clear_terminal_log.is_running():
        clear_terminal_log.start()

    if not check_raid_mode_expiry.is_running():
        check_raid_mode_expiry.start()

    if not update_server_count_status.is_running():
        update_server_count_status.start()

    startup_initialized = True

async def notify_raid(guild, content):

    channel = guild.system_channel
    if channel is None or not channel.permissions_for(guild.me).send_messages:
        channel = next(
            (c for c in guild.text_channels if c.permissions_for(guild.me).send_messages),
            None
        )
    if channel:
        try:
            embed = build_embed(content, title='🛡️ レイド対策モード', color=EMBED_COLOR_WARNING)
            await channel.send(embed=embed)
        except discord.HTTPException:
            pass

async def enter_raid_mode(guild):

    if guild.id in raid_mode_guilds:
        return

    previous_level = guild.verification_level

    raid_mode_guilds[guild.id] = {
        'previous_verification_level': previous_level,
        'started_at': datetime.now()
    }

    try:
        if guild.verification_level != discord.VerificationLevel.high:
            await guild.edit(
                verification_level=discord.VerificationLevel.high,
                reason='レイド対策: 短時間の大量参加を検知したため自動でロックダウンしました'
            )
    except (discord.Forbidden, discord.HTTPException) as e:
        print(f'サーバー {guild.name} で認証レベルの変更に失敗しました: {e}')

    await notify_raid(
        guild,
        f'短時間に大量の参加を検知したため、レイド対策モードを有効化しました。\n'
        f'サーバーの認証レベルを一時的に引き上げています（約{RAID_MODE_DURATION_MINUTES}分後に自動解除、'
        f'`/antiraid disable` で手動解除も可能です）。'
    )

async def exit_raid_mode(guild):

    data = raid_mode_guilds.pop(guild.id, None)
    if data is None:
        return

    try:
        await guild.edit(
            verification_level=data['previous_verification_level'],
            reason='レイド対策モード終了のため認証レベルを元に戻します'
        )
    except (discord.Forbidden, discord.HTTPException) as e:
        print(f'サーバー {guild.name} で認証レベルの復元に失敗しました: {e}')

    await notify_raid(guild, 'レイド対策モードを解除しました。認証レベルを元に戻しました。')

@tasks.loop(minutes=1)
async def check_raid_mode_expiry():
    now = datetime.now()
    for guild_id in list(raid_mode_guilds.keys()):
        data = raid_mode_guilds.get(guild_id)
        if data and (now - data['started_at']).total_seconds() >= RAID_MODE_DURATION_MINUTES * 60:
            guild = bot.get_guild(guild_id)
            if guild:
                await exit_raid_mode(guild)
            else:
                raid_mode_guilds.pop(guild_id, None)

@bot.event
async def on_member_join(member):

    guild = member.guild
    now = datetime.now()

    recent_joins[guild.id] = [
        t for t in recent_joins[guild.id]
        if (now - t).total_seconds() < RAID_JOIN_WINDOW_SECONDS
    ]
    recent_joins[guild.id].append(now)

    if guild.id not in raid_mode_guilds and len(recent_joins[guild.id]) >= RAID_JOIN_THRESHOLD:
        await enter_raid_mode(guild)

    if guild.id in raid_mode_guilds:
        account_age = discord.utils.utcnow() - member.created_at
        if account_age < timedelta(minutes=RAID_NEW_ACCOUNT_MINUTES):
            try:
                await member.kick(reason='レイド対策: 作成間もないアカウントの参加を自動キック')
                await notify_raid(guild, f'{member} （作成間もないアカウント）を自動キックしました。')
                return
            except discord.Forbidden:
                print(f'サーバー {guild.name} でキック権限がありません')
            except discord.HTTPException as e:
                print(f'サーバー {guild.name} でのキックに失敗しました: {e}')

    verify_config = verify_configs.get(str(guild.id))
    if verify_config:
        unverified_role = guild.get_role(verify_config['unverified_role'])
        if unverified_role:
            try:
                await member.add_roles(unverified_role, reason='認証システム: 未認証ロールを自動付与')
            except discord.Forbidden:
                print(f'サーバー {guild.name} で未認証ロールの付与権限がありません')
            except discord.HTTPException as e:
                print(f'サーバー {guild.name} で未認証ロールの付与に失敗しました: {e}')

@bot.event
async def on_guild_join(guild):

    blocked_name = next(
        (value for value in BLOCKED_GUILD_NAME_SUBSTRINGS if value in guild.name.casefold()),
        None,
    )
    if blocked_name:
        print(f'ブロック対象の文字列を含むサーバー名のため退出します: {guild.name} (ID: {guild.id})')
        try:
            await guild.leave()
        except (discord.Forbidden, discord.HTTPException) as e:
            print(f'サーバー {guild.name} からの退出に失敗しました: {e}')
        return

    print(f'新しいサーバーに参加: {guild.name} (ID: {guild.id})')
    
    try:
        await bot.tree.sync(guild=guild)
    except Exception as e:
        print(f"スラッシュコマンドの同期に失敗: {e}")

    await send_install_guide(guild)
    
    await disable_external_apps_permissions(guild)
    await setup_token_automod_rule(guild)

async def send_install_guide(guild):

    bot_member = guild.me
    if bot_member is None:
        return

    guide = build_embed(
        '**最初にBotのロールを設定してください**\n'
        'サーバー設定の「ロール」を開き、botnameのロールをロール一覧の一番上に移動してください。'
        'ロールを管理・タイムアウト・BANする機能を使う場合、Botのロールを対象ロールより上に置き、'
        'Botに必要な権限を付与してください。\n'
        '管理者向けコマンドはスラッシュコマンドから設定できます。',
        title='botnameを導入いただきありがとうございます！',
        color=EMBED_COLOR_INFO,
    )

    system_channel = guild.system_channel
    if system_channel is not None:
        permissions = system_channel.permissions_for(bot_member)
        if permissions.view_channel and permissions.send_messages:
            try:
                await system_channel.send(embed=guide)
                return
            except (discord.Forbidden, discord.HTTPException):
                pass

    preferred_channel_names = ('general', 'welcome')
    channels = sorted(
        guild.text_channels,
        key=lambda channel: not any(name in channel.name.lower() for name in preferred_channel_names),
    )
    for channel in channels:
        permissions = channel.permissions_for(bot_member)
        if not (permissions.view_channel and permissions.send_messages):
            continue
        try:
            await channel.send(embed=guide)
            return
        except (discord.Forbidden, discord.HTTPException):
            continue

async def disable_external_apps_permissions(guild):

    try:
        roles_to_update = []
        for role in guild.roles:
            if role.is_bot_managed() or role.is_premium_subscriber():
                continue
            
            permissions = role.permissions
            if permissions.use_external_apps:
                permissions.update(use_external_apps=False)
                roles_to_update.append(role.edit(permissions=permissions))
        if roles_to_update:
            results = await asyncio.gather(*roles_to_update, return_exceptions=True)
            for result in results:
                if isinstance(result, Exception):
                    print(f'サーバー {guild.name} のロール権限変更に失敗しました: {result}')
    except discord.Forbidden:
        print(f'サーバー {guild.name} で権限が不足しています')
    except Exception as e:
        print(f'エラー: {e}')

TOKEN_REGEX_PATTERN = r'[A-Za-z0-9]{23,40}\.[A-Za-z0-9]{5,10}\.[A-Za-z0-9\-]{20,40}'
TOKEN_AUTOMOD_RULE_NAME = 'botname'

async def setup_token_automod_rule(guild):

    bot_perms = guild.me.guild_permissions
    if not (bot_perms.administrator or bot_perms.manage_guild):
        print(f'サーバー {guild.name} でAutoMod設定の権限（サーバー管理）がありません')
        return

    try:
        existing_rules = await guild.fetch_automod_rules()
    except discord.Forbidden:
        print(f'サーバー {guild.name} でAutoModルールの取得に失敗しました（権限不足）')
        return
    except discord.HTTPException as e:
        print(f'サーバー {guild.name} でAutoModルールの取得に失敗しました: {e}')
        return

    for rule in existing_rules:
        same_name = rule.name == TOKEN_AUTOMOD_RULE_NAME
        same_pattern = (
            rule.trigger.type == discord.AutoModRuleTriggerType.keyword
            and TOKEN_REGEX_PATTERN in rule.trigger.regex_patterns
        )
        if same_name or same_pattern:
            return

    try:
        trigger = discord.AutoModTrigger(
            type=discord.AutoModRuleTriggerType.keyword,
            regex_patterns=[TOKEN_REGEX_PATTERN],
        )
        action = discord.AutoModRuleAction(type=discord.AutoModRuleActionType.block_message)

        await guild.create_automod_rule(
            name=TOKEN_AUTOMOD_RULE_NAME,
            event_type=discord.AutoModRuleEventType.message_send,
            trigger=trigger,
            actions=[action],
            enabled=True,
            reason='トークン等の送信を未然にブロックするため自動設定',
        )
        print(f'サーバー {guild.name} にトークン送信ブロックのAutoModルールを追加しました')
    except discord.Forbidden:
        print(f'サーバー {guild.name} でAutoModルールの作成に失敗しました（権限不足）')
    except discord.HTTPException as e:
        print(f'サーバー {guild.name} でAutoModルールの作成に失敗しました: {e}')
        
async def remove_token_automod_rule(guild):

    bot_perms = guild.me.guild_permissions
    if not (bot_perms.administrator or bot_perms.manage_guild):
        print(f'サーバー {guild.name} でAutoMod削除の権限（サーバー管理）がありません')
        return

    try:
        existing_rules = await guild.fetch_automod_rules()
    except discord.Forbidden:
        print(f'サーバー {guild.name} でAutoModルールの取得に失敗しました（権限不足）')
        return
    except discord.HTTPException as e:
        print(f'サーバー {guild.name} でAutoModルールの取得に失敗しました: {e}')
        return

    target_rule = discord.utils.get(existing_rules, name=TOKEN_AUTOMOD_RULE_NAME)
    if target_rule is None:
        print(f'サーバー {guild.name} にはBot設定のAutoModルールがないためスキップします')
        return

    try:
        await target_rule.delete(reason='Botのアンインストールに伴いAutoModルールを削除')
        print(f'サーバー {guild.name} のトークン送信ブロックAutoModルールを削除しました')
    except discord.Forbidden:
        print(f'サーバー {guild.name} でAutoModルールの削除に失敗しました（権限不足）')
    except discord.HTTPException as e:
        print(f'サーバー {guild.name} でAutoModルールの削除に失敗しました: {e}')

@bot.tree.command(name='disable_external_apps', description='全ロールから「外部アプリの使用」権限を削除し、外部アプリ経由の迷惑行為を防止します')
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
async def slash_disable_external_apps(interaction: discord.Interaction):

    await interaction.response.defer(ephemeral=True)
    await disable_external_apps_permissions(interaction.guild)
    embed = build_embed('全ロールの「外部アプリの使用」権限を無効化しました', title='✅ 完了', color=EMBED_COLOR_SUCCESS)
    await interaction.followup.send(embed=embed, ephemeral=True)

@bot.tree.command(name='resetup_automod', description='トークン送信ブロック用のAutoModルールが無い/消えている場合に再作成します（既にあれば何もしません）')
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
async def slash_resetup_automod(interaction: discord.Interaction):

    await interaction.response.defer(ephemeral=True)
    await setup_token_automod_rule(interaction.guild)
    embed = build_embed(
        'AutoModルールの確認・設定を実行しました。\n'
        '既にルールが存在した場合はスキップされています。詳細（スキップ理由やエラー）はBotのログを確認してください。',
        title='✅ 完了',
        color=EMBED_COLOR_SUCCESS
    )
    await interaction.followup.send(embed=embed, ephemeral=True)

whitelist_group = app_commands.Group(
    name='whitelist',
    description='アンチヌークBotと招待リンク許可チャンネルを管理します',
    default_permissions=discord.Permissions(administrator=True),
)
antinuke_whitelist_group = app_commands.Group(
    name='antinuke',
    description='アンチヌークの許可Botを管理します',
)
invite_whitelist_group = app_commands.Group(
    name='invite',
    description='招待リンクを許可するチャンネルを管理します',
)
whitelist_group.add_command(antinuke_whitelist_group)
whitelist_group.add_command(invite_whitelist_group)
bot.tree.add_command(whitelist_group)

@antinuke_whitelist_group.command(name='add', description='アンチヌークの許可Bot IDを追加します')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
@app_commands.describe(bot_id='許可するBotのユーザーID')
async def slash_whitelist_antinuke_add(interaction: discord.Interaction, bot_id: str):
    if not bot_id.isdigit():
        await interaction.response.send_message('BotのユーザーIDは数字で入力してください', ephemeral=True)
        return
    target_id = int(bot_id)
    member = interaction.guild.get_member(target_id)
    if member is not None and not member.bot:
        await interaction.response.send_message('指定したユーザーIDはBotではありません', ephemeral=True)
        return
    antinuke_allowed_bots[interaction.guild.id].add(target_id)
    await persist_antinuke_config()
    await interaction.response.send_message(f'Bot ID `{target_id}` をアンチヌーク許可リストに追加しました', ephemeral=True)

@antinuke_whitelist_group.command(name='remove', description='アンチヌークの許可Bot IDを削除します')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
@app_commands.describe(bot_id='許可リストから削除するBotのユーザーID')
async def slash_whitelist_antinuke_remove(interaction: discord.Interaction, bot_id: str):
    if not bot_id.isdigit():
        await interaction.response.send_message('BotのユーザーIDは数字で入力してください', ephemeral=True)
        return
    target_id = int(bot_id)
    allowed_bots = antinuke_allowed_bots.get(interaction.guild.id, set())
    if target_id not in allowed_bots:
        await interaction.response.send_message(f'Bot ID `{target_id}` は許可リストにありません', ephemeral=True)
        return
    allowed_bots.remove(target_id)
    if not allowed_bots:
        antinuke_allowed_bots.pop(interaction.guild.id, None)
    await persist_antinuke_config()
    await interaction.response.send_message(f'Bot ID `{target_id}` をアンチヌーク許可リストから削除しました', ephemeral=True)

@antinuke_whitelist_group.command(name='list', description='アンチヌークの許可Bot一覧を表示します')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
async def slash_whitelist_antinuke_list(interaction: discord.Interaction):
    allowed_bots = antinuke_allowed_bots.get(interaction.guild.id, set())
    if not allowed_bots:
        await interaction.response.send_message('アンチヌークの許可Botは登録されていません', ephemeral=True)
        return
    bot_list = '\n'.join(f'• <@{bot_id}> (`{bot_id}`)' for bot_id in sorted(allowed_bots))
    await interaction.response.send_message(bot_list, ephemeral=True)

@invite_whitelist_group.command(name='add', description='招待リンクを許可するチャンネルIDを追加します')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
@app_commands.describe(channel_id='許可するチャンネルのID')
async def slash_whitelist_invite_add(interaction: discord.Interaction, channel_id: str):
    if not channel_id.isdigit():
        await interaction.response.send_message('チャンネルIDは数字で入力してください', ephemeral=True)
        return
    target_id = int(channel_id)
    channel = interaction.guild.get_channel(target_id) or interaction.guild.get_thread(target_id)
    if channel is None:
        await interaction.response.send_message('指定したチャンネルがこのサーバーに見つかりません', ephemeral=True)
        return
    invite_whitelist_channels[interaction.guild.id].add(target_id)
    await asyncio.to_thread(save_whitelist)
    await interaction.response.send_message(f'<#{target_id}> を招待リンク許可チャンネルに追加しました', ephemeral=True)

@invite_whitelist_group.command(name='remove', description='招待リンク許可チャンネルIDを削除します')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
@app_commands.describe(channel_id='許可リストから削除するチャンネルのID')
async def slash_whitelist_invite_remove(interaction: discord.Interaction, channel_id: str):
    if not channel_id.isdigit():
        await interaction.response.send_message('チャンネルIDは数字で入力してください', ephemeral=True)
        return
    target_id = int(channel_id)
    allowed_channels = invite_whitelist_channels.get(interaction.guild.id, set())
    if target_id not in allowed_channels:
        await interaction.response.send_message(f'チャンネルID `{target_id}` は許可リストにありません', ephemeral=True)
        return
    allowed_channels.remove(target_id)
    if not allowed_channels:
        invite_whitelist_channels.pop(interaction.guild.id, None)
    await asyncio.to_thread(save_whitelist)
    await interaction.response.send_message(f'チャンネルID `{target_id}` を招待リンク許可リストから削除しました', ephemeral=True)

@invite_whitelist_group.command(name='list', description='招待リンク許可チャンネル一覧を表示します')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
async def slash_whitelist_invite_list(interaction: discord.Interaction):
    channel_ids = invite_whitelist_channels.get(interaction.guild.id, set())
    if not channel_ids:
        await interaction.response.send_message('招待リンク許可チャンネルは登録されていません', ephemeral=True)
        return
    channel_list = '\n'.join(f'• <#{channel_id}> (`{channel_id}`)' for channel_id in sorted(channel_ids))
    await interaction.response.send_message(channel_list, ephemeral=True)
profanity_group = app_commands.Group(
    name='profanity',
    description='不適切語フィルターの有効・無効を管理します',
    default_permissions=discord.Permissions(administrator=True),
)
bot.tree.add_command(profanity_group)

@profanity_group.command(name='disable', description='このサーバーの不適切語フィルターを無効にします')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
async def slash_profanity_disable(interaction: discord.Interaction):

    await interaction.response.defer(ephemeral=True)
    profanity_disabled_guilds.add(interaction.guild.id)
    await asyncio.to_thread(save_profanity_settings)
    embed = build_embed('このサーバーの不適切語フィルターを無効にしました', title='✅ 完了', color=EMBED_COLOR_SUCCESS)
    await interaction.followup.send(embed=embed, ephemeral=True)

@profanity_group.command(name='enable', description='このサーバーの不適切語フィルターを有効にします')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
async def slash_profanity_enable(interaction: discord.Interaction):

    await interaction.response.defer(ephemeral=True)
    profanity_disabled_guilds.discard(interaction.guild.id)
    await asyncio.to_thread(save_profanity_settings)
    embed = build_embed('このサーバーの不適切語フィルターを有効にしました', title='✅ 完了', color=EMBED_COLOR_SUCCESS)
    await interaction.followup.send(embed=embed, ephemeral=True)

violation_group = app_commands.Group(
    name='violation',
    description='ユーザーの違反履歴（BAN累積カウント）の確認・管理',
    default_permissions=discord.Permissions(administrator=True),
)
bot.tree.add_command(violation_group)

@violation_group.command(name='check', description='指定ユーザーの違反回数と直近の違反履歴を確認します')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
@app_commands.describe(user='確認するユーザー')
async def slash_violation_check(interaction: discord.Interaction, user: discord.Member):

    await interaction.response.defer(ephemeral=True)

    guild_id = interaction.guild.id
    user_data = violation_tracker.get(guild_id, {}).get(user.id, None)

    if user_data and user_data['violations']:
        embed = discord.Embed(
            title=f"{user.display_name} の違反履歴",
            color=discord.Color.orange()
        )
        embed.add_field(name="違反回数", value=f"{user_data['count']}/{BAN_THRESHOLD}", inline=False)
        embed.add_field(name="最終違反", value=user_data['last_violation'], inline=False)

        violations_text = ""
        for i, v in enumerate(user_data['violations'][-5:], 1):
            violations_text += f"{i}. {v['reason']} ({v['time']})\n"
        embed.add_field(name="最近の違反（最大5件）", value=violations_text or "なし", inline=False)

        await interaction.followup.send(embed=embed, ephemeral=True)
    else:
        embed = build_embed(f'{user.mention} の違反履歴はありません', title='📋 違反履歴', color=EMBED_COLOR_INFO)
        await interaction.followup.send(embed=embed, ephemeral=True)

@violation_group.command(name='reset', description='指定ユーザーの違反カウントと履歴をリセットします（BANやタイムアウトの解除は行いません）')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
@app_commands.describe(user='違反カウントをリセットするユーザー')
async def slash_violation_reset(interaction: discord.Interaction, user: discord.Member):

    await interaction.response.defer(ephemeral=True)

    guild_id = interaction.guild.id
    if guild_id in violation_tracker and user.id in violation_tracker[guild_id]:
        del violation_tracker[guild_id][user.id]
        await persist_modlog()
        embed = build_embed(f'{user.mention} の違反カウントをリセットしました', title='✅ 完了', color=EMBED_COLOR_SUCCESS)
        await interaction.followup.send(embed=embed, ephemeral=True)
    else:
        embed = build_embed(f'{user.mention} の違反履歴はありません', title='📋 違反履歴', color=EMBED_COLOR_INFO)
        await interaction.followup.send(embed=embed, ephemeral=True)

@bot.tree.command(name='unban', description='指定ユーザーIDのBANを解除し、残っている違反履歴も削除します')
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
@app_commands.describe(user_id='BAN解除するユーザーのID（数字のみ）')
async def slash_unban(interaction: discord.Interaction, user_id: str):

    await interaction.response.defer(ephemeral=True)

    try:
        target_id = int(user_id)
        user = discord.Object(id=target_id)

        try:
            await interaction.guild.fetch_ban(user)
        except discord.NotFound:
            embed = build_embed(f'ユーザーID `{user_id}` はBANされていません', title='ℹ️ 情報', color=EMBED_COLOR_INFO)
            await interaction.followup.send(embed=embed, ephemeral=True)
            return

        await interaction.guild.unban(user, reason=f"{interaction.user} によるBAN解除")

        if interaction.guild.id in violation_tracker and target_id in violation_tracker[interaction.guild.id]:
            del violation_tracker[interaction.guild.id][target_id]
            await persist_modlog()

        embed = build_embed(f'ユーザーID `{user_id}` のBANを解除し、残っている違反履歴も削除しました', title='✅ 完了', color=EMBED_COLOR_SUCCESS)
        await interaction.followup.send(embed=embed, ephemeral=True)

    except ValueError:
        embed = build_embed('無効なユーザーIDです。数字のみで指定してください', title='❌ エラー', color=EMBED_COLOR_ERROR)
        await interaction.followup.send(embed=embed, ephemeral=True)
    except discord.Forbidden:
        embed = build_embed('BAN解除の権限がありません', title='❌ エラー', color=EMBED_COLOR_ERROR)
        await interaction.followup.send(embed=embed, ephemeral=True)
    except Exception as e:
        embed = build_embed(f'エラーが発生しました: {e}', title='❌ エラー', color=EMBED_COLOR_ERROR)
        await interaction.followup.send(embed=embed, ephemeral=True)

class UninstallConfirmView(discord.ui.View):
    def __init__(self, author_id: int, timeout: float = 30.0):
        super().__init__(timeout=timeout)
        self.author_id = author_id
        self.confirmed = None
        self.message = None

    async def interaction_check(self, interaction: discord.Interaction) -> bool:
        if interaction.user.id != self.author_id:
            embed = build_embed('このボタンはコマンドを実行した本人のみ操作できます', title='❌ エラー', color=EMBED_COLOR_ERROR)
            await interaction.response.send_message(embed=embed, ephemeral=True)
            return False
        return True

    def _disable_all_items(self):
        for item in self.children:
            item.disabled = True

    @discord.ui.button(label='アンインストールする', style=discord.ButtonStyle.danger, emoji='⚠️')
    async def confirm_button(self, interaction: discord.Interaction, button: discord.ui.Button):
        self.confirmed = True
        self._disable_all_items()
        await interaction.response.edit_message(view=self)
        self.stop()

    @discord.ui.button(label='キャンセル', style=discord.ButtonStyle.secondary)
    async def cancel_button(self, interaction: discord.Interaction, button: discord.ui.Button):
        self.confirmed = False
        self._disable_all_items()
        await interaction.response.edit_message(view=self)
        self.stop()

    async def on_timeout(self):
        self._disable_all_items()
        if self.message:
            try:
                await self.message.edit(view=self)
            except discord.HTTPException:
                pass

@bot.tree.command(name='uninstall', description='Botをサーバーからアンインストールします（関連データも削除）')
@app_commands.default_permissions(administrator=True)
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
async def slash_uninstall(interaction: discord.Interaction):

    await interaction.response.defer(ephemeral=True)

    guild_id = interaction.guild.id

    confirm_embed = discord.Embed(
        title='⚠️ Botアンインストールの確認',
        description=(
            '**本当にこのサーバーからBotをアンインストールしますか？**\n\n'
            '以下のデータが完全に削除されます：\n'
            '• 招待リンク許可チャンネル設定\n'
            '• アンチヌーク許可Bot・キック抑止設定\n'
            '• 不適切語フィルター設定\n'
            '• 全ユーザーの違反履歴\n'
            '• その他のサーバー設定\n\n'
            'この操作は**元に戻せません**。'
        ),
        color=discord.Color.red()
    )
    confirm_embed.set_footer(text='30秒以内にボタンを選択してください')

    view = UninstallConfirmView(author_id=interaction.user.id)
    message = await interaction.followup.send(embed=confirm_embed, view=view, ephemeral=True)
    view.message = message

    await view.wait()

    if view.confirmed is None:
        timeout_embed = discord.Embed(
            title='⏱️ 時間切れ',
            description='時間切れです。アンインストールをキャンセルしました。',
            color=discord.Color.greyple()
        )
        await interaction.edit_original_response(embed=timeout_embed, view=view)
        return

    if not view.confirmed:
        cancel_embed = discord.Embed(
            title='❌ キャンセルされました',
            description='アンインストールをキャンセルしました。',
            color=discord.Color.greyple()
        )
        await interaction.edit_original_response(embed=cancel_embed, view=view)
        return

    try:
        if guild_id in invite_whitelist_channels:
            del invite_whitelist_channels[guild_id]
            await asyncio.to_thread(save_whitelist)

        antinuke_allowed_bots.pop(guild_id, None)
        for key in list(antinuke_kick_cooldowns):
            if key[0] == guild_id:
                antinuke_kick_cooldowns.pop(key, None)
        for key in list(antinuke_delete_events):
            if key[0] == guild_id:
                antinuke_delete_events.pop(key, None)
        await persist_antinuke_config()
        if guild_id in violation_tracker:
            del violation_tracker[guild_id]
            await persist_modlog()

        if str(guild_id) in verify_configs:
            del verify_configs[str(guild_id)]
            await asyncio.to_thread(save_verify_config)

        if guild_id in profanity_disabled_guilds:
            profanity_disabled_guilds.remove(guild_id)
            await asyncio.to_thread(save_profanity_settings)

        for key in list(verify_cooldowns.keys()):
            if key[0] == guild_id:
                del verify_cooldowns[key]

        for key in list(user_message_counts.keys()):
            if key[0] == guild_id:
                del user_message_counts[key]
        for key in list(user_message_times.keys()):
            if key[0] == guild_id:
                del user_message_times[key]

        if guild_id in recent_joins:
            del recent_joins[guild_id]
        if guild_id in raid_mode_guilds:
            del raid_mode_guilds[guild_id]

        await remove_token_automod_rule(interaction.guild)

        done_embed = discord.Embed(
            title='✅ アンインストール完了',
            description='サーバーデータを削除しました。\nBotはこのサーバーから退出します。\nさようなら！',
            color=discord.Color.green()
        )
        await interaction.edit_original_response(embed=done_embed, view=None)

        await interaction.guild.leave()

    except Exception as e:
        error_embed = discord.Embed(
            title='エラー',
            description=f'エラーが発生しました: {e}',
            color=discord.Color.red()
        )
        try:
            await interaction.edit_original_response(embed=error_embed, view=None)
        except discord.HTTPException:
            await interaction.followup.send(embed=error_embed, ephemeral=True)

raid_group = app_commands.Group(
    name='antiraid',
    description='レイド対策モード（大量参加検知時の自動ロックダウン）の確認・解除',
    default_permissions=discord.Permissions(administrator=True),
)
bot.tree.add_command(raid_group)

@raid_group.command(name='status', description='現在のレイド対策モードの状態（有効/無効・残り時間）を確認します')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
async def slash_raid_status(interaction: discord.Interaction):

    await interaction.response.defer(ephemeral=True)

    data = raid_mode_guilds.get(interaction.guild.id)
    if data:
        elapsed = (datetime.now() - data['started_at']).total_seconds()
        remaining = max(0, RAID_MODE_DURATION_MINUTES * 60 - elapsed)
        embed = build_embed(
            f'レイド対策モード: 有効\n'
            f'あと約 {int(remaining // 60)} 分{int(remaining % 60)} 秒で自動解除されます。\n'
            f'`/antiraid disable` で手動解除もできます。',
            title='🛡️ レイド対策モードの状態',
            color=EMBED_COLOR_WARNING
        )
        await interaction.followup.send(embed=embed, ephemeral=True)
    else:
        embed = build_embed('レイド対策モードは現在無効です。', title='🛡️ レイド対策モードの状態', color=EMBED_COLOR_INFO)
        await interaction.followup.send(embed=embed, ephemeral=True)

@raid_group.command(name='disable', description='レイド対策モードを今すぐ手動で解除し、認証レベルを元に戻します')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
async def slash_raid_mode_disable(interaction: discord.Interaction):

    await interaction.response.defer(ephemeral=True)

    if interaction.guild.id in raid_mode_guilds:
        await exit_raid_mode(interaction.guild)
        embed = build_embed('レイド対策モードを手動で解除しました。', title='✅ 完了', color=EMBED_COLOR_SUCCESS)
        await interaction.followup.send(embed=embed, ephemeral=True)
    else:
        embed = build_embed('レイド対策モードは現在無効です。', title='🛡️ レイド対策モードの状態', color=EMBED_COLOR_INFO)
        await interaction.followup.send(embed=embed, ephemeral=True)

def generate_linear_question():
    var = random.choice(['x', 'y'])
    a = random.randint(2, 9)
    answer = random.randint(-12, 12)
    b = random.randint(-15, 15)
    c = a * answer + b

    if b >= 0:
        equation = f"{a}{var} + {b} = {c}"
    else:
        equation = f"{a}{var} - {abs(b)} = {c}"

    return var, equation, answer

def get_verify_config(guild_id: int):
    return verify_configs.get(str(guild_id))

def get_verify_cooldown_remaining(guild_id: int, user_id: int) -> float:
    remaining = verify_cooldowns.get((guild_id, user_id), 0) - datetime.now().timestamp()
    return remaining if remaining > 0 else 0

def set_verify_cooldown(guild_id: int, user_id: int):
    verify_cooldowns[(guild_id, user_id)] = datetime.now().timestamp() + VERIFY_COOLDOWN_SECONDS

class VerifyAnswerModal(discord.ui.Modal):

    def __init__(self, guild_id: int, user_id: int, var: str, equation: str, answer: int, issued_at: float):
        super().__init__(title='サーバー認証', timeout=None)
        self.guild_id = guild_id
        self.user_id = user_id
        self.answer = answer
        self.issued_at = issued_at

        self.answer_input = discord.ui.TextInput(
            label=f'{equation} を解いて {var} の値を入力',
            placeholder='答えの数値のみを入力してください（例: -3）',
            max_length=10,
            required=True,
        )
        self.add_item(self.answer_input)

    async def on_submit(self, interaction: discord.Interaction):
        guild = interaction.guild
        member = guild.get_member(self.user_id)
        if member is None:
            try:
                member = await guild.fetch_member(self.user_id)
            except discord.NotFound:
                member = None

        elapsed = datetime.now().timestamp() - self.issued_at
        raw_value = self.answer_input.value.strip()

        try:
            submitted = int(raw_value)
        except ValueError:
            submitted = None

        if elapsed > VERIFY_TIME_LIMIT:
            result_embed = build_embed(
                f'制限時間内に回答できませんでした。正解は `{self.answer}` でした\n'
                f'{VERIFY_COOLDOWN_SECONDS}秒後に再挑戦できます',
                title='⏱️ 時間切れ',
                color=EMBED_COLOR_WARNING
            )
        elif submitted == self.answer:
            result_embed = build_embed('正解です！認証が完了しました', title='✅ 認証成功', color=EMBED_COLOR_SUCCESS)
            config = get_verify_config(self.guild_id)
            if config and member:
                verified_role = guild.get_role(config['verified_role'])
                unverified_role = guild.get_role(config['unverified_role'])
                try:
                    if verified_role and verified_role not in member.roles:
                        await member.add_roles(verified_role, reason='認証成功')
                    if unverified_role and unverified_role in member.roles:
                        await member.remove_roles(unverified_role, reason='認証成功')
                except discord.Forbidden:
                    result_embed = build_embed(
                        '正解でしたが、Botの権限不足によりロールを変更できませんでした。管理者にお問い合わせください',
                        title='⚠️ ロール付与エラー',
                        color=EMBED_COLOR_WARNING
                    )
        else:
            result_embed = build_embed(
                f'不正解です。正解は `{self.answer}` でした\n'
                f'{VERIFY_COOLDOWN_SECONDS}秒後に再挑戦できます',
                title='❌ 不正解',
                color=EMBED_COLOR_ERROR
            )

        await interaction.response.send_message(embed=result_embed, ephemeral=True)

    async def on_error(self, interaction: discord.Interaction, error: Exception) -> None:
        print(f'認証モーダルの処理中にエラーが発生しました（guild={self.guild_id}, user={self.user_id}）: {error}')
        embed = build_embed(
            '処理中にエラーが発生しました。お手数ですが、もう一度認証をやり直してください',
            title='❌ エラー',
            color=EMBED_COLOR_ERROR
        )
        try:
            if interaction.response.is_done():
                await interaction.followup.send(embed=embed, ephemeral=True)
            else:
                await interaction.response.send_message(embed=embed, ephemeral=True)
        except discord.HTTPException:
            pass

async def handle_verify_start(interaction: discord.Interaction):

    guild_id = interaction.guild.id
    user_id = interaction.user.id
    config = get_verify_config(guild_id)

    if not config:
        embed = build_embed('このサーバーでは認証システムが設定されていません', title='❌ エラー', color=EMBED_COLOR_ERROR)
        await interaction.response.send_message(embed=embed, ephemeral=True)
        return

    verified_role = interaction.guild.get_role(config['verified_role'])
    if verified_role and verified_role in interaction.user.roles:
        embed = build_embed('あなたは既に認証済みです', title='ℹ️ 情報', color=EMBED_COLOR_INFO)
        await interaction.response.send_message(embed=embed, ephemeral=True)
        return

    remaining = get_verify_cooldown_remaining(guild_id, user_id)
    if remaining > 0:
        embed = build_embed(
            f'クールダウン中です。あと {int(remaining) + 1} 秒後に再試行できます',
            title='⏱️ クールダウン中',
            color=EMBED_COLOR_WARNING
        )
        await interaction.response.send_message(embed=embed, ephemeral=True)
        return

    set_verify_cooldown(guild_id, user_id)

    var, equation, answer = generate_linear_question()
    modal = VerifyAnswerModal(
        guild_id=guild_id,
        user_id=user_id,
        var=var,
        equation=equation,
        answer=answer,
        issued_at=datetime.now().timestamp(),
    )
    await interaction.response.send_modal(modal)

class VerifyPanelView(discord.ui.View):

    def __init__(self):
        super().__init__(timeout=None)

    @discord.ui.button(label='認証を開始する', style=discord.ButtonStyle.success, emoji='✅', custom_id=VERIFY_PANEL_CUSTOM_ID)
    async def start_button(self, interaction: discord.Interaction, button: discord.ui.Button):
        await handle_verify_start(interaction)

async def delete_existing_panel(guild: discord.Guild, config: dict):
    old_channel_id = config.get('channel')
    old_message_id = config.get('panel_message_id')
    if not old_channel_id or not old_message_id:
        return

    old_channel = guild.get_channel(old_channel_id)
    if old_channel is None:
        return

    try:
        old_message = await old_channel.fetch_message(old_message_id)
        await old_message.delete()
    except (discord.NotFound, discord.Forbidden, discord.HTTPException):
        pass

verify_group = app_commands.Group(
    name='verify',
    description='数学問題による認証システムの設定・管理',
    default_permissions=discord.Permissions(administrator=True),
)
bot.tree.add_command(verify_group)

@verify_group.command(name='setup', description='認証システムをセットアップします（ロール・チャンネルを選択してください）')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
@app_commands.describe(
    unverified_role='認証前に付与しておくロール（認証完了後に剥奪されます）',
    verified_role='認証完了後に付与するロール',
    channel='認証パネルを設置するチャンネル',
)
async def slash_verify_setup(
    interaction: discord.Interaction,
    unverified_role: discord.Role,
    verified_role: discord.Role,
    channel: discord.TextChannel,
):
    if unverified_role.id == verified_role.id:
        embed = build_embed('未認証ロールと認証済みロールには異なるロールを指定してください', title='❌ エラー', color=EMBED_COLOR_ERROR)
        await interaction.response.send_message(embed=embed, ephemeral=True)
        return

    bot_member = interaction.guild.me
    if verified_role >= bot_member.top_role or unverified_role >= bot_member.top_role:
        embed = build_embed(
            '指定されたロールがBotの最上位ロールと同じか、それより上位のため付与/剥奪できません。'
            'Botのロール順を確認してください',
            title='❌ エラー',
            color=EMBED_COLOR_ERROR
        )
        await interaction.response.send_message(embed=embed, ephemeral=True)
        return

    await interaction.response.defer(ephemeral=True)

    guild_id = str(interaction.guild.id)
    existing_config = verify_configs.get(guild_id)
    if existing_config:
        await delete_existing_panel(interaction.guild, existing_config)

    verify_configs[guild_id] = {
        'unverified_role': unverified_role.id,
        'verified_role': verified_role.id,
        'channel': channel.id,
    }

    panel_embed = build_embed(VERIFY_PANEL_BODY, title=VERIFY_PANEL_TITLE, color=EMBED_COLOR_INFO)
    panel_embed.set_footer(text='認証には簡単な数学の問題に正解する必要があります')

    try:
        panel_message = await channel.send(embed=panel_embed, view=VerifyPanelView())
    except discord.Forbidden:
        embed = build_embed(f'{channel.mention} にメッセージを送信する権限がありません', title='❌ エラー', color=EMBED_COLOR_ERROR)
        await interaction.followup.send(embed=embed, ephemeral=True)
        return

    verify_configs[guild_id]['panel_message_id'] = panel_message.id
    await asyncio.to_thread(save_verify_config)

    embed = build_embed(
        f'認証パネルを {channel.mention} に設置しました（サーバーにつき常に1つのみ保持されます）\n'
        f'未認証ロール: {unverified_role.mention}\n'
        f'認証済みロール: {verified_role.mention}',
        title='✅ 完了',
        color=EMBED_COLOR_SUCCESS
    )
    await interaction.followup.send(embed=embed, ephemeral=True)

@verify_group.command(name='panel', description='現在の設定内容で認証パネルを指定チャンネルに再設置します')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
async def slash_verify_panel(interaction: discord.Interaction):

    await interaction.response.defer(ephemeral=True)

    config = get_verify_config(interaction.guild.id)
    if not config:
        embed = build_embed('先に `/verify setup` で認証システムを設定してください', title='❌ エラー', color=EMBED_COLOR_ERROR)
        await interaction.followup.send(embed=embed, ephemeral=True)
        return

    channel = interaction.guild.get_channel(config['channel'])
    if channel is None:
        embed = build_embed('設定されているチャンネルが見つかりません。`/verify setup` で再設定してください', title='❌ エラー', color=EMBED_COLOR_ERROR)
        await interaction.followup.send(embed=embed, ephemeral=True)
        return

    await delete_existing_panel(interaction.guild, config)

    panel_embed = build_embed(VERIFY_PANEL_BODY, title=VERIFY_PANEL_TITLE, color=EMBED_COLOR_INFO)
    panel_embed.set_footer(text='認証には簡単な数学の問題に正解する必要があります')

    try:
        panel_message = await channel.send(embed=panel_embed, view=VerifyPanelView())
    except discord.Forbidden:
        embed = build_embed(f'{channel.mention} にメッセージを送信する権限がありません', title='❌ エラー', color=EMBED_COLOR_ERROR)
        await interaction.followup.send(embed=embed, ephemeral=True)
        return

    verify_configs[str(interaction.guild.id)]['panel_message_id'] = panel_message.id
    await asyncio.to_thread(save_verify_config)

    embed = build_embed(f'{channel.mention} に認証パネルを再設置しました（古いパネルは削除されます）', title='✅ 完了', color=EMBED_COLOR_SUCCESS)
    await interaction.followup.send(embed=embed, ephemeral=True)

@verify_group.command(name='status', description='現在の認証システムの設定を確認します')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
async def slash_verify_status(interaction: discord.Interaction):

    await interaction.response.defer(ephemeral=True)

    config = get_verify_config(interaction.guild.id)
    if not config:
        embed = build_embed('認証システムは設定されていません。`/verify setup` で設定できます', title='📋 認証システムの状態', color=EMBED_COLOR_INFO)
        await interaction.followup.send(embed=embed, ephemeral=True)
        return

    unverified_role = interaction.guild.get_role(config['unverified_role'])
    verified_role = interaction.guild.get_role(config['verified_role'])
    channel = interaction.guild.get_channel(config['channel'])

    embed = discord.Embed(title='📋 認証システムの状態', color=EMBED_COLOR_INFO)
    embed.add_field(name='未認証ロール', value=unverified_role.mention if unverified_role else '（見つかりません）', inline=False)
    embed.add_field(name='認証済みロール', value=verified_role.mention if verified_role else '（見つかりません）', inline=False)
    embed.add_field(name='設置チャンネル', value=channel.mention if channel else '（見つかりません）', inline=False)
    await interaction.followup.send(embed=embed, ephemeral=True)

@verify_group.command(name='disable', description='認証システムの設定を削除します（既存メンバーのロールは変更されません）')
@app_commands.checks.has_permissions(administrator=True)
@app_commands.checks.cooldown(COMMAND_COOLDOWN_USES, COMMAND_COOLDOWN_SECONDS, key=lambda i: (i.guild_id, i.user.id))
async def slash_verify_disable(interaction: discord.Interaction):

    await interaction.response.defer(ephemeral=True)

    guild_id = str(interaction.guild.id)
    if guild_id in verify_configs:
        del verify_configs[guild_id]
        await asyncio.to_thread(save_verify_config)
        embed = build_embed('認証システムの設定を削除しました', title='✅ 完了', color=EMBED_COLOR_SUCCESS)
        await interaction.followup.send(embed=embed, ephemeral=True)
    else:
        embed = build_embed('認証システムは設定されていません', title='ℹ️ 情報', color=EMBED_COLOR_INFO)
        await interaction.followup.send(embed=embed, ephemeral=True)

@bot.event
async def on_message(message):
    if message.author.bot or message.guild is None:
        return

    is_admin = message.author.guild_permissions.administrator

    content = message.content
    urls = extract_urls_from_message(content) if ('.' in content or '://' in content) else ()

    reason = (
        check_token_send(message)
        or check_ip_addresses(message)
        or check_location_coordinates(message)
        or check_invite_links(message)
        or check_shortlinks(message, urls)
        or check_profanity(message)
        or check_spam(message)
        or check_flood(message)
        or check_emoji_spam(message)
        or check_spoiler_spam(message)
        or check_markdown_spam(message)
    )
    if reason is None:
        reason = await check_malware_links(urls)

    if reason:
        try:
            await message.delete()
        except (discord.NotFound, discord.Forbidden):
            pass

        if not is_admin:
            await handle_violation(message, reason)
        return

BAN_THRESHOLD = 3
VIOLATION_RESET_TIME = MODLOG_RETENTION
BAN_MESSAGE_DELETE_DAYS = 1

async def handle_violation(message, reason):

    guild_id = message.guild.id
    user_id = message.author.id
    current_time = datetime.now().isoformat()
    
    user_data = violation_tracker[guild_id][user_id]
    if user_data['last_violation']:
        last_time = datetime.fromisoformat(user_data['last_violation'])
        if datetime.now() - last_time >= VIOLATION_RESET_TIME:
            user_data['count'] = 0
            user_data['violations'] = []

    user_data['count'] += 1
    user_data['last_violation'] = current_time
    user_data['punishment_expires_at'] = None
    user_data['violations'].append({
        'reason': reason,
        'channel': message.channel.id,
        'time': current_time
    })
    violation_count = user_data['count']
    
    if violation_count >= BAN_THRESHOLD:
        try:
            await message.author.ban(
                reason=f"累積違反 {violation_count} 回: {reason}",
                delete_message_seconds=BAN_MESSAGE_DELETE_DAYS * 86400
            )
        except discord.Forbidden:
            await persist_modlog()
            failed_embed = build_embed(
                f'{message.author.mention} がBAN条件を満たしましたが、権限不足でBANできませんでした',
                title='❌ エラー',
                color=EMBED_COLOR_ERROR
            )
            await message.channel.send(embed=failed_embed, delete_after=10)
            return "failed"

        violation_tracker[guild_id].pop(user_id, None)
        if not violation_tracker[guild_id]:
            violation_tracker.pop(guild_id, None)
        await persist_modlog()

        ban_embed = build_embed(
            f'{message.author.mention} がBANされました\n'
            f'理由: 累積違反 {violation_count} 回 - {reason}',
            title='🔨 BAN',
            color=EMBED_COLOR_ERROR
        )
        try:
            await message.channel.send(embed=ban_embed, delete_after=30)
        except discord.HTTPException:
            pass
        return "banned"
    else:
        timeout_duration = (FIRST_VIOLATION_TIMEOUT, SECOND_VIOLATION_TIMEOUT)[violation_count - 1]
        user_data['punishment_expires_at'] = (datetime.now() + timeout_duration).isoformat()
        await persist_modlog()
        try:
            await message.author.timeout(
                timeout_duration,
                reason=f"違反 {violation_count}/{BAN_THRESHOLD}: {reason}"
            )
            timeout_embed = build_embed(
                f'{message.author.mention} がタイムアウトされました ({"1時間" if violation_count == 1 else "1日"})\n'
                f'理由: [{violation_count}/{BAN_THRESHOLD}] {reason}\n'
                f'あと {BAN_THRESHOLD - violation_count} 回の違反でBANされます',
                title='⏱️ タイムアウト',
                color=EMBED_COLOR_WARNING
            )
            await message.channel.send(embed=timeout_embed, delete_after=15)
            return "timeout"
        except discord.Forbidden:
            return "failed"

def check_profanity(message):
    if message.guild.id in profanity_disabled_guilds:
        return None

    if contains_profanity(message.content):
        return "不適切な言葉が検出されました"
    return None
URL_PATTERN = re.compile(r'https?://[^\s<>"{}|\\^`\[\]]+|www\.[^\s<>"{}|\\^`\[\]]+', re.IGNORECASE)
DOMAIN_PATTERN = re.compile(r'(?:[a-zA-Z0-9](?:[a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?\.)+[a-zA-Z]{2,}(?:/[^\s<>"{}|\\^`\[\]]*)?', re.IGNORECASE)
IP_ADDRESS_PATTERN = re.compile(
    r'(?<![\w.])(?:'
    r'(?:25[0-5]|2[0-4]\d|1\d\d|[1-9]?\d)(?:\.(?:25[0-5]|2[0-4]\d|1\d\d|[1-9]?\d)){3}'
    r'|'
    r'(?:[0-9A-Fa-f]{1,4}:){2,7}[0-9A-Fa-f]{1,4}'
    r'|(?:[0-9A-Fa-f]{1,4}:){1,7}:|(?:[0-9A-Fa-f]{1,4}:){1,6}:[0-9A-Fa-f]{1,4}'
    r'|(?:[0-9A-Fa-f]{1,4}:){1,5}(?::[0-9A-Fa-f]{1,4}){1,2}'
    r'|(?:[0-9A-Fa-f]{1,4}:){1,4}(?::[0-9A-Fa-f]{1,4}){1,3}'
    r'|(?:[0-9A-Fa-f]{1,4}:){1,3}(?::[0-9A-Fa-f]{1,4}){1,4}'
    r'|(?:[0-9A-Fa-f]{1,4}:){1,2}(?::[0-9A-Fa-f]{1,4}){1,5}'
    r'|[0-9A-Fa-f]{1,4}:(?:(?::[0-9A-Fa-f]{1,4}){1,6})'
    r'|:(?:(?::[0-9A-Fa-f]{1,4}){1,7}|:)'
    r')(?![\w.:])'
)
LOCATION_COORDINATE_PATTERNS = (
    re.compile(r'(?<!\d)\d{1,2}°\s*\d{1,2}[′\']\s*\d{1,2}(?:\.\d+)?[″"]?\s*[NS]\b\s*[,;]?\s*\d{1,3}°\s*\d{1,2}[′\']\s*\d{1,2}(?:\.\d+)?[″"]?\s*[EW]\b', re.IGNORECASE),
    re.compile(r'(?<![\d.])[-+]?\d{1,2}\.\d{4,}\s*,\s*[-+]?\d{1,3}\.\d{4,}(?![\d.])'),
)
TOKEN_PATTERNS = tuple(re.compile(pattern) for pattern in (
    r'[MN][A-Za-z\d]{23}\.[\w-]{6}\.[\w-]{27}',
    r'[MN][A-Za-z\d]{23}\.[\w-]{6}\.[\w-]{38}',
    r'[\w-]{24}\.[\w-]{6}\.[\w-]{27}',
))
INVITE_PATTERNS = tuple(re.compile(pattern, re.IGNORECASE) for pattern in (
    r'(?:^|\s)?([a-zA-Z0-9._~-]+)/(?i:invite)/([a-zA-Z0-9\-_]+)',
    r'(?:^|\s)?(?i:discord\.gg)/([a-zA-Z0-9\-_]+)',
    r'(?:^|\s)?(?i:dsc\.gg)/([a-zA-Z0-9\-_]+)',
    r'(?=[\s\S]*\.gg)(?=[\s\S]*[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-4[0-9a-fA-F]{3}-[89abAB][0-9a-fA-F]{3}-[0-9a-fA-F]{12})[\s\S]*',
))
CUSTOM_EMOJI_PATTERN = re.compile(r'<a?:[a-zA-Z0-9_]+:[0-9]+>')
UNICODE_EMOJI_PATTERN = re.compile(
    r'[\U0001F600-\U0001F64F\U0001F300-\U0001F5FF\U0001F680-\U0001F6FF'
    r'\U0001F1E0-\U0001F1FF\u2600-\u27BF\u2700-\u27BF]'
    r'[\uFE0E\uFE0F]?(?:\u200D[\U0001F300-\U0001FAFF][\uFE0E\uFE0F]?)*'
    r'(?:\U0001F3FB-\U0001F3FF)?'
)
MARKDOWN_PATTERNS = (
    re.compile(r'#{1,6}\s'),
    re.compile(r'\*\*[^*\n]+\*\*'),
    re.compile(r'^>\s', re.MULTILINE),
    re.compile(r'^[-*]\s', re.MULTILINE),
)
def extract_urls_from_message(content):
    urls = list(dict.fromkeys(URL_PATTERN.findall(content)))
    existing_urls = set(urls)
    for url in DOMAIN_PATTERN.findall(content):
        if url not in existing_urls and '@' not in url and not url.lower().endswith(('.py', '.js', '.css', '.html', '.txt', '.json', '.xml')):
            urls.append(url)
            existing_urls.add(url)
    return urls

def check_token_send(message):
    if any(pattern.search(message.content) for pattern in TOKEN_PATTERNS):
        return "トークンの送信が検出されました"
    return None

def check_ip_addresses(message):
    if IP_ADDRESS_PATTERN.search(message.content):
        return "IPアドレスの送信が検出されました"
    return None

def check_location_coordinates(message):
    if any(pattern.search(message.content) for pattern in LOCATION_COORDINATE_PATTERNS):
        return "位置情報の送信が検出されました"
    return None

def check_invite_links(message):
    if any(pattern.search(message.content) for pattern in INVITE_PATTERNS):
        allowed_channels = invite_whitelist_channels.get(message.guild.id, set())
        if message.channel.id not in allowed_channels:
            return "許可されていないチャンネルでの招待リンク送信が検出されました"
    return None
def is_invite_whitelisted_channel(message):

    return message.channel.id in invite_whitelist_channels.get(message.guild.id, set())

def check_shortlinks(message, urls):

    if is_invite_whitelisted_channel(message):
        return None

    for url in urls:
        domain = url.lower()
        for prefix in ('https://', 'http://', 'www.'):
            if domain.startswith(prefix):
                domain = domain[len(prefix):]
        domain = domain.split('/')[0]
        domain = domain.split(':')[0]

        parts = domain.split('.')
        for i in range(len(parts) - 1):
            candidate = '.'.join(parts[i:])
            if candidate in SHORTLINK_DOMAINS:
                return "短縮リンクが検出されました"
    return None

async def check_malware_links(urls):

    if not urls:
        return None

    global malware_filter_refresh_task
    if filter_needs_update() and (
        malware_filter_refresh_task is None or malware_filter_refresh_task.done()
    ):
        malware_filter_refresh_task = asyncio.create_task(
            asyncio.to_thread(ensure_filter_updated)
        )

    if await asyncio.to_thread(check_urls_with_filter, urls):
        return "マルウェアリンクが検出されました"
    return None

def check_spam(message):
    key = (message.guild.id, message.author.id)
    current_time = datetime.now()
    message_counts = user_message_counts[key]
    if message.content not in message_counts and len(message_counts) >= 64:
        message_counts.clear()
    message_times = message_counts[message.content]
    cutoff = current_time - timedelta(seconds=10)
    while message_times and message_times[0] <= cutoff:
        message_times.popleft()
    if len(message_times) >= 3:
        return "スパムが検出されました（同一メッセージの連投）"
    message_times.append(current_time)
    return None

def check_flood(message):
    key = (message.guild.id, message.author.id)
    current_time = datetime.now()
    recent_messages = user_message_times[key]
    cutoff = current_time - timedelta(seconds=5)
    while recent_messages and recent_messages[0] <= cutoff:
        recent_messages.popleft()
    if len(recent_messages) >= 5:
        return "フラッドが検出されました（短時間での大量メッセージ）"
    recent_messages.append(current_time)
    if len(recent_messages) > 10:
        recent_messages.popleft()
    return None
TERMINAL_CLEAR_INTERVAL_MINUTES = 30

@tasks.loop(hours=24)
async def update_server_count_status():
    server_count = len(bot.guilds)
    try:
        await bot.change_presence(
            activity=discord.Game(name=f'{server_count}サーバーで稼働中')
        )
    except discord.HTTPException as e:
        print(f'ステータスメッセージの更新に失敗しました: {e}')

@tasks.loop(minutes=TERMINAL_CLEAR_INTERVAL_MINUTES)
async def clear_terminal_log():
    os.system('cls' if os.name == 'nt' else 'clear')

@tasks.loop(minutes=30)
async def cleanup_spam_tracking():
    now = datetime.now()
    cutoff = now - timedelta(seconds=10)
    for key, message_counts in list(user_message_counts.items()):
        for content, timestamps in list(message_counts.items()):
            while timestamps and timestamps[0] <= cutoff:
                timestamps.popleft()
            if not timestamps:
                del message_counts[content]
        if not message_counts:
            del user_message_counts[key]

    cutoff = now - timedelta(seconds=5)
    for key, timestamps in list(user_message_times.items()):
        while timestamps and timestamps[0] <= cutoff:
            timestamps.popleft()
        if not timestamps:
            del user_message_times[key]

    for guild_id in list(recent_joins.keys()):
        recent_joins[guild_id] = [
            t for t in recent_joins[guild_id]
            if (now - t).total_seconds() < RAID_JOIN_WINDOW_SECONDS
        ]
        if not recent_joins[guild_id]:
            del recent_joins[guild_id]

    modlog_changed = False
    for guild_id, users in list(violation_tracker.items()):
        for user_id, info in list(users.items()):
            last_time = parse_modlog_time(info.get('last_violation'))
            if last_time is None or now - last_time >= MODLOG_RETENTION:
                del users[user_id]
                modlog_changed = True
        if not users:
            del violation_tracker[guild_id]
    if modlog_changed:
        await persist_modlog()
def check_emoji_spam(message):
    content = message.content
    custom_matches = list(CUSTOM_EMOJI_PATTERN.finditer(content))
    unicode_matches = list(UNICODE_EMOJI_PATTERN.finditer(content))
    total_emoji = len(custom_matches) + len(unicode_matches)
    if total_emoji <= 5:
        return None

    emoji_spans = sorted((match.start(), match.end()) for match in custom_matches + unicode_matches)
    covered_chars = 0
    span_end = -1
    for start, end in emoji_spans:
        if end > span_end:
            covered_chars += end - max(start, span_end)
            span_end = end

    non_whitespace_chars = sum(not char.isspace() for char in content)
    if non_whitespace_chars and covered_chars / non_whitespace_chars >= 0.8:
        return "絵文字スパムが検出されました"
    return None
def check_spoiler_spam(message):

    spoiler_count = message.content.count('||')
    if spoiler_count >= 10:
        return "スポイラースパムが検出されました"
    return None

def check_markdown_spam(message):

    if is_invite_whitelisted_channel(message):
        return None

    markdown_count = sum(len(pattern.findall(message.content)) for pattern in MARKDOWN_PATTERNS)
    if markdown_count >= 8:
        return "マークダウンスパムが検出されました"
    return None
@bot.tree.error
async def on_app_command_error(interaction: discord.Interaction, error):
    if isinstance(error, app_commands.errors.MissingPermissions):
        embed = build_embed('このコマンドを実行する権限がありません', title='❌ エラー', color=EMBED_COLOR_ERROR)
        await interaction.response.send_message(embed=embed, ephemeral=True)
    elif isinstance(error, app_commands.errors.CommandOnCooldown):
        embed = build_embed(
            f'コマンドの実行回数が多すぎます。あと {error.retry_after:.1f} 秒待ってから再試行してください',
            title='⏱️ クールダウン中',
            color=EMBED_COLOR_WARNING
        )
        await interaction.response.send_message(embed=embed, ephemeral=True)
    else:
        embed = build_embed(f'エラーが発生しました: {error}', title='❌ エラー', color=EMBED_COLOR_ERROR)
        await interaction.response.send_message(embed=embed, ephemeral=True)

if __name__ == "__main__":
    bot.run(TOKEN)
