"""Worksheet of the figures of the report text (maker: the subagent). Text processing only; it starts no process.

Lists, by text line, every number, time, date and digest outside fenced code blocks, outside tagged quotations
(verbatim, checked by quote_check.py) and outside the line numbers of `path:N` citations (checked by cite_check.py).
The two tables made by script (the snapshot and inventory tables) are reported as blocks.
With a claims file as third argument it also reports every figure of the text that does not occur in that file.
Usage: python3 -I figures_worksheet.py TEXT OUTFILE [CLAIMS]
"""
import re
import sys

text_path, out_path = sys.argv[1:3]
claims = None
if len(sys.argv) > 3:
    with open(sys.argv[3], encoding='utf-8') as h:
        claims = h.read()
with open(text_path, encoding='utf-8') as h:
    lines = h.read().split('\n')
TOK = re.compile(r'\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z|\d{4}-\d{2}-\d{2}|\d{2}:\d{2}:\d{2}|\d{2}:\d{2}'
                 r'|\b(?=[0-9a-f]*[a-f])(?=[0-9a-f]*[0-9])[0-9a-f]{7,64}\b|\d+(?:,\d{3})+|\d+(?:\.\d+)+|\d+')
fence = False
rows = []
table_block = None
for i, line in enumerate(lines, 1):
    if line.startswith('```'):
        fence = not fence
        continue
    if fence:
        continue
    if line.startswith('| `TurmiteLean/Highways/PlateauLastVisitSupportArcs/') or line.startswith('| `scripts/plateau_last'):
        table_block = 'snapshot table'
    elif re.match(r'^\| \d+ \| thm \|', line):
        table_block = 'inventory table'
    else:
        table_block = None
    s = re.sub(r'«[^«»]*»\[(?:C|M2):[^\]]+\]', ' ', line)
    s = re.sub(r'`[A-Za-z0-9_/.]+\.lean:[0-9]+`', ' ', s)
    s = re.sub(r'\[(?:C|M2):[^\]]+\]', ' ', s)
    toks = TOK.findall(s)
    if toks:
        rows.append((i, table_block, toks))
out = [f'text: {text_path}']
missing = set()
for i, block, toks in rows:
    if block:
        out.append(f'{i} [{block}] {" ".join(toks)}')
        continue
    out.append(f'{i} {" ".join(toks)}')
    if claims is not None:
        for t in toks:
            if t not in claims:
                missing.add(t)
if claims is not None:
    out.insert(1, f'figures outside the two script tables that do not occur in the claims file: '
                  f'{sorted(missing) if missing else "none"}')
with open(out_path, 'x', encoding='utf-8') as h:
    h.write('\n'.join(out) + '\n')
print('\n'.join(out[:3]))
print(f'lines with figures: {len(rows)}')
