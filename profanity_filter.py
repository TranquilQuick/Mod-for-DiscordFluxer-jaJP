import re
from pathlib import Path


BASE_DIR = Path(__file__).resolve().parent


def _load_pattern(filename):
    words = {
        line.strip().lower()
        for line in (BASE_DIR / filename).read_text(encoding='utf-8').splitlines()
        if line.strip()
    }

    phrases = sorted((word for word in words if ' ' in word), key=len, reverse=True)
    single_words = sorted((word for word in words if ' ' not in word), key=len, reverse=True)
    alternatives = []
    if phrases:
        alternatives.append('(?:' + '|'.join(re.escape(word) for word in phrases) + ')')
    if single_words:
        alternatives.append(
            r'(?<!\w)(?:' + '|'.join(re.escape(word) for word in single_words) + r')(?!\w)'
        )
    return re.compile('|'.join(alternatives)) if alternatives else None


_PROFANITY_PATTERNS = (
    _load_pattern('wordlist-ja.txt'),
    _load_pattern('wordlist-en.txt'),
)


def contains_profanity(text):
    normalized_text = text.lower()
    return any(pattern and pattern.search(normalized_text) for pattern in _PROFANITY_PATTERNS)
