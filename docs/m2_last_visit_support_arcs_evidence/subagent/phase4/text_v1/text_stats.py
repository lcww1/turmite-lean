"""Statistics of the report text (maker: the subagent). Text processing only; it starts no process.

Prose words: whitespace-separated tokens of the lines outside fenced code blocks, tables (lines beginning with |) and
block quotations (lines beginning with >); headings count as prose. The conservative count adds the words of the
tagged quotations that stand in tables and block quotations. Longest line and the lines over 118 characters are taken
over the same prose lines. Also: lines, bytes, sha256 of the whole file, and the words per section.
Usage: python3 -I text_stats.py TEXT OUTFILE
"""
import hashlib
import re
import sys

text_path, out_path = sys.argv[1:3]
with open(text_path, 'rb') as h:
    data = h.read()
lines = data.decode('utf-8').split('\n')
if lines and lines[-1] == '':
    lines.pop()
fence = False
prose_words = 0
extra_words = 0
longest = (0, 0)
over = []
section = 'preamble'
per_section = {}
qpat = re.compile(r'«([^«»]*)»\[(?:C|M2):[^\]]+\]')
for i, line in enumerate(lines, 1):
    if line.startswith('```'):
        fence = not fence
        continue
    if fence:
        continue
    if line.startswith('## '):
        section = line[3:].split('.')[0]
    if line.startswith('|') or line.startswith('>'):
        extra = sum(len(q.split()) for q in qpat.findall(line))
        extra_words += extra
        per_section.setdefault(section, [0, 0])[1] += extra
        continue
    n = len(line.split())
    prose_words += n
    per_section.setdefault(section, [0, 0])[0] += n
    if len(line) > longest[0]:
        longest = (len(line), i)
    if len(line) > 118:
        over.append((i, len(line)))
out = [f'text: {text_path}',
       f'lines: {len(lines)}; bytes: {len(data)}; sha256: {hashlib.sha256(data).hexdigest()}',
       f'prose words (outside code blocks, tables and block quotations): {prose_words}',
       f'words of tagged quotations inside tables and block quotations: {extra_words}',
       f'conservative count (prose + those quotations): {prose_words + extra_words}',
       f'longest prose line: {longest[0]} characters (text line {longest[1]})',
       f'prose lines over 118 characters: {over if over else "none"}',
       'words per section (prose, quotations in tables and block quotations):']
for k, v in per_section.items():
    out.append(f'  {k}: {v[0]}, {v[1]}')
with open(out_path, 'x', encoding='utf-8') as h:
    h.write('\n'.join(out) + '\n')
print('\n'.join(out))
