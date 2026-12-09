"""Phase 4: count prose words and line lengths of a Markdown text (text processing only; starts no process).

Usage: python3 -I count_words.py <text.md>
Prose = every line outside fenced code blocks, tables (lines starting with '|') and block quotations (lines starting
with '>'); headings are counted as prose. Words are whitespace-separated tokens.
"""
import sys

path = sys.argv[1]
with open(path, encoding='utf-8') as f:
    lines = f.read().split('\n')
in_code = False
section = 'preamble'
words = {}
order = []
longest = (0, 0, '')
over = []
for i, line in enumerate(lines, 1):
    if line.startswith('```'):
        in_code = not in_code
        continue
    if in_code or line.startswith('|') or line.startswith('>'):
        continue
    if line.startswith('## '):
        section = line[3:].strip()
    if section not in words:
        words[section] = 0
        order.append(section)
    n = len(line.split())
    words[section] += n
    if len(line) > longest[0]:
        longest = (len(line), i, line[:60])
    if len(line) > 118:
        over.append((i, len(line)))
total = sum(words.values())
print('file:', path)
for s in order:
    print('%6d  %s' % (words[s], s))
print('total prose words:', total)
print('prose words in the ten numbered sections:', sum(words[s] for s in order if s[:1].isdigit()))
print('longest prose line: %d characters, line %d: %r' % longest)
print('prose lines over 118 characters:', len(over), over[:20])
print('lines in file:', len(lines) - (1 if lines and lines[-1] == '' else 0))
print('unclosed code block:', in_code)
