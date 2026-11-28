"""word_count_main.py -- Phase 4: word counts of the main text, in all and per part.

Usage: python3 -I word_count_main.py TEXT_MD
Words are whitespace-separated tokens (code spans, citations and table cells included), the same count as
cite_check.py. The text is cut at its level-2 headings ("## "): the part before the first one (title and branch line)
and one part per heading. Prints each part's heading, its words and its limit, then the total; exit 1 if any limit
is exceeded.
"""
import sys

limits = {'Summary': 160, 'Part A': 1600, 'Part B': 2800, 'Part C': 650}
text = open(sys.argv[1], encoding='utf-8').read()
parts, current, lines = [], '(title and branch line)', []
for line in text.split('\n'):
    if line.startswith('## '):
        parts.append((current, lines))
        current, lines = line[3:].strip(), []
    lines.append(line)
parts.append((current, lines))
total, over = 0, []
for name, body in parts:
    words = len('\n'.join(body).split())
    total += words
    key = next((k for k in limits if name.startswith(k)), None)
    limit = limits.get(key)
    flag = '' if limit is None or words <= limit else '  OVER'
    if flag:
        over.append(name)
    print(f'{name}: {words} words' + (f' (limit {limit}){flag}' if limit else ''))
whole = len(text.split())
print(f'total: {total} words (whole-text count {whole}; limit 5200)' + ('  OVER' if whole > 5200 else ''))
sys.exit(1 if over or whole > 5200 or total != whole else 0)
