# Mod-for-DiscordFluxer-jaJP
mainは2種ありますがリスト名などが競合するため実行前にどちらかを消してください。残ったほうをmain.pyに改名してください。

## 主な機能
Fluxer版に完全または部分的に無いものは*をつけています。
- 招待リンク、短縮リンク、マルウェアリンクの検出
- 日本語・英語の不適切語フィルター
- スパム、連投、フラッド、絵文字・スポイラー・Markdownスパムの対策
- 違反時のタイムアウトと、累積違反時のBAN*
- サーバー認証パネルと未認証ロールの管理*
- レイド対策とトークン送信防止用AutoMod*
- スラッシュコマンドによる各機能・設定の管理

## URLフィルタリング
uBO形式のTXTを推奨しています。例として以下などが挙げられますが独自のものを使用しても動作に問題はありません。(当リポジトリとの関係は無いです。)
- [malware-filter/malware-filter](https://gitlab.com/malware-filter/malware-filter)
- [malware-filter/phishing-filter](https://gitlab.com/malware-filter/phishing-filter)
