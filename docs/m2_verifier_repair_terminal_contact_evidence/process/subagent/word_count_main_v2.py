"""word_count_main_v2.py -- Phase 5: word counts of the second version of the main text, in all and per part.

Usage: python3 -I word_count_main_v2.py TEXT_MD
The same count as word_count_main.py and cite_check.py (whitespace-separated tokens, code spans, citations and table
cells included), with the limits of the Phase 5 brief: Summary 160, Part A 1,680, Part B 2,800, Part C 800, at most
5,450 in all. Exit 1 if a limit is exceeded.
"""
import sys

limits = {'Summary': 160, 'Part A': 1680, 'Part B': 2800, 'Part C': 800}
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
print(f'total: {total} words (whole-text count {whole}; limit 5450)' + ('  OVER' if whole > 5450 else ''))
sys.exit(1 if over or whole > 5450 or total != whole else 0)
