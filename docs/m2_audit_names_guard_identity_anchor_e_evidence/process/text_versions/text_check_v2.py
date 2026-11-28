"""text_check_v2.py -- Phase 3 step 3 (version 2 of text_check.py: the limits are arguments): word counts of a draft of this milestone's own text (A/main_text_v*.md).
A word is a white-space separated token holding at least one letter or digit (table rules, pipes, arrows and lone
punctuation are not words); the raw token count is printed too. Limits: arguments (Phase 3: 2,000 words in all,
Summary 140). Counts per "## " section. Prints the sha256 and the line count. Read only.
Usage: python3 -I text_check_v2.py TEXT MAX_WORDS MAX_SUMMARY
"""
import hashlib, re, sys

path, MAXW, MAXS = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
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
print(f'words: {total} (limit {MAXW}); raw white-space tokens: {raw}')
summary = None
for name, body in sections:
    n = len(words('\n'.join(body)))
    print(f'  section {name!r}: {n} words')
    if name.lower().startswith('summary'):
        summary = n
print(f'Summary: {summary} words (limit {MAXS})')
ok = total <= MAXW and summary is not None and summary <= MAXS
print('RESULT: ' + ('WITHIN THE LIMITS' if ok else 'OVER A LIMIT OR NO SUMMARY'))
sys.exit(0 if ok else 1)
