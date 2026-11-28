"""text_check.py -- Phase 2 step 7: word counts of a draft of this milestone's own text (A/main_text_v*.md).
A word is a white-space separated token holding at least one letter or digit (table rules, pipes, arrows and lone
punctuation are not words); the raw token count is printed too. Limits (the brief): at most 1,700 words in all; the
Summary at most 130. Counts per "## " section. Prints the sha256 and the line count. Read only.
Usage: python3 -I text_check.py TEXT
"""
import hashlib, re, sys

path = sys.argv[1]
text = open(path, encoding='utf-8').read()
words = lambda s: [t for t in s.split() if re.search(r'[0-9A-Za-zÀ-ɏͰ-Ͽ]', t)]
sections, current = [], ['(before the first section)', []]
for line in text.split('\n'):
    if line.startswith('## '):
        sections.append(current)
        current = [line[3:].strip(), []]
    else:
        current[1].append(line)
sections.append(current)
total = len(words(text))
raw = len(text.split())
print(f'{path}: {len(text.splitlines())} lines, {len(text.encode())} bytes, sha256 {hashlib.sha256(text.encode()).hexdigest()}')
print(f'words: {total} (limit 1,700); raw white-space tokens: {raw}')
summary = None
for name, body in sections:
    n = len(words('\n'.join(body)))
    print(f'  section {name!r}: {n} words')
    if name.lower().startswith('summary'):
        summary = n
print(f'Summary: {summary} words (limit 130)')
ok = total <= 1700 and summary is not None and summary <= 130
print('RESULT: ' + ('WITHIN THE LIMITS' if ok else 'OVER A LIMIT OR NO SUMMARY'))
sys.exit(0 if ok else 1)
