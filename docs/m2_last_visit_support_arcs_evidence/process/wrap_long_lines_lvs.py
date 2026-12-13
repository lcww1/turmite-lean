#!/usr/bin/env python3
"""Orchestrator (lvs): wrap the lines of a Markdown text that are longer than the width and are not table lines,
code-block lines or quotation lines; a numbered item continues at four spaces, any other line at its own indent
(two spaces for a line that begins a bullet). Asserts that the words of the text are unchanged. Text only.
usage: python3 -I wrap_long_lines_lvs.py <input> <output file (must not exist)> [<width, default 118>]"""
import os, re, sys, textwrap
if len(sys.argv) not in (3, 4):
    sys.exit(__doc__)
src, out = sys.argv[1:3]
W = int(sys.argv[3]) if len(sys.argv) == 4 else 118
assert not os.path.exists(out), 'exists already'
lines = open(src, encoding='utf-8').read().split('\n')
res, code, n = [], False, 0
for ln in lines:
    if ln.startswith('```'):
        code = not code
    if code or len(ln) <= W or ln.startswith('#') or ln.lstrip().startswith('|') or ln.lstrip().startswith('>'):
        res.append(ln)
        continue
    m = re.match(r'^(\d+\. |- |\s+)', ln)
    lead = m.group(1) if m else ''
    if re.match(r'^\d+\. $', lead):
        sub = '    '
    elif lead == '- ':
        sub = '  '
    else:
        sub = lead
    w = textwrap.wrap(ln, width=W, subsequent_indent=sub, break_long_words=False, break_on_hyphens=False)
    res.extend(w)
    n += 1
a = open(src, encoding='utf-8').read().split()
b = '\n'.join(res).split()
assert a == b, 'words changed'
open(out, 'w', encoding='utf-8').write('\n'.join(res))
over = [i + 1 for i, l in enumerate(res) if len(l) > W and not l.lstrip().startswith('|') and not l.startswith('#')]
print('lines wrapped: %d | output lines %d | lines over %d outside tables: %s' % (n, len(res), W, over))
