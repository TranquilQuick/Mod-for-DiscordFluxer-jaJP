import requests
from urllib.parse import unquote, urlparse
import re
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from functools import lru_cache
from threading import Lock

FILTER_URLS = [
    "filter_url_here",
]
BLOCKED_TLDS = {'.ru', '.su', '.cy', '.st', '.vip', '.top', '.xin', '.bond', '.win', '.help', '.finance', '.cfd', '.world'}

_filter_cache = {
    'update_interval': 12 * 60 * 60,
}


class _FilterSnapshot:

    __slots__ = ('domains', 'patterns', 'last_update', 'generation')

    def __init__(self, domains, patterns, last_update, generation):
        self.domains = domains
        self.patterns = patterns
        self.last_update = last_update
        self.generation = generation


_filter_snapshot = _FilterSnapshot(frozenset(), (), 0, 0)

_session = requests.Session()
_filter_update_lock = Lock()


def _parse_filter_text(text, domains, wildcard_domains):
    for line in text.split('\n'):
        line = line.strip()

        if not line or line.startswith('!') or line.startswith('['):
            continue

        if line.startswith('||') and '^' in line:
            domain = line[2:].split('^')[0]
        elif not line.startswith(('|', '/', '@', '#')) and '.' in line:
            domain = line.rstrip('^')
        else:
            continue

        if not domain:
            continue

        if '*' in domain:
            wildcard_domains.add(domain.lower())
        else:
            domains.add(domain.lower())


def _fetch_filter(url):
    try:
        response = _session.get(url, timeout=10)
        if response.status_code == 200:
            return response.text
    except Exception as e:
        print(f"フィルター取得エラー ({url}): {e}")
    return None


def _download_filter_list_unlocked():
    global _filter_snapshot
    domains = set()
    wildcard_domains = set()
    success = False

    with ThreadPoolExecutor(max_workers=min(8, len(FILTER_URLS)) or 1) as executor:
        future_to_url = {executor.submit(_fetch_filter, url): url for url in FILTER_URLS}

        for future in as_completed(future_to_url):
            text = future.result()
            if text is not None:
                _parse_filter_text(text, domains, wildcard_domains)
                success = True

    if success:
        patterns = tuple(
            re.compile(re.escape(domain).replace(r'\*', '.*'), re.IGNORECASE)
            for domain in wildcard_domains
        )
        _filter_snapshot = _FilterSnapshot(
            frozenset(domains),
            patterns,
            time.time(),
            _filter_snapshot.generation + 1,
        )
        _check_url_cached.cache_clear()
        print(f"フィルターを更新: {len(domains)} ドメイン, {len(patterns)} パターン ({len(FILTER_URLS)} リスト)")

    return success


def download_filter_list():
    with _filter_update_lock:
        return _download_filter_list_unlocked()


def filter_is_available():
    snapshot = _filter_snapshot
    return bool(snapshot.domains or snapshot.patterns)


def filter_needs_update():
    snapshot = _filter_snapshot
    return (
        not (snapshot.domains or snapshot.patterns)
        or time.time() - snapshot.last_update > _filter_cache['update_interval']
    )


def ensure_filter_updated():
    if not filter_needs_update():
        return True

    with _filter_update_lock:
        if not filter_needs_update():
            return True
        return _download_filter_list_unlocked()


def extract_domain_from_url(url):
    try:
        if not url.startswith(('http://', 'https://')):
            url = 'http://' + url

        parsed = urlparse(url)
        domain = unquote(parsed.hostname or '')

        if domain.startswith('www.'):
            domain = domain[4:]

        return domain.lower()
    except Exception:
        return None


def _domain_matches(domain, domains):
    if domain in domains:
        return True

    parts = domain.split('.')
    for i in range(1, len(parts) - 1):
        parent = '.'.join(parts[i:])
        if parent in domains:
            return True

    return False


@lru_cache(maxsize=8192)
def _check_url_cached(url, snapshot):
    try:
        full_url = url if url.startswith(('http://', 'https://')) else 'http://' + url
        domain = extract_domain_from_url(url)
        if not domain:
            return False

        if any(domain == tld.lstrip('.') or domain.endswith(tld) for tld in BLOCKED_TLDS):
            return True

        if _domain_matches(domain, snapshot.domains):
            return True

        if snapshot.patterns:
            for pattern in snapshot.patterns:
                if pattern.search(full_url) or pattern.search(domain):
                    return True

        return False

    except Exception as e:
        print(f"URLチェックエラー: {e}")
        return False


def check_url_with_filter(url, *, refresh_cache=True):
    if refresh_cache and not ensure_filter_updated():
        return False
    if not filter_is_available():
        return False

    normalized_url = url if url.startswith(('http://', 'https://')) else 'http://' + url
    return _check_url_cached(normalized_url, _filter_snapshot)


def check_urls_with_filter(urls):
    if not filter_is_available():
        return False

    snapshot = _filter_snapshot
    for url in urls:
        normalized_url = url if url.startswith(('http://', 'https://')) else 'http://' + url
        if _check_url_cached(normalized_url, snapshot):
            return True
    return False
