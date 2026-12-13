#!/usr/bin/env python3
"""Orchestrator (lvs): re-flow a Markdown text of the session to a width. Every block of prose (a paragraph, or the
items of a bulleted or numbered list, with their continuation lines) is filled to the width; headings, table rows,
fenced code blocks and blank lines stay as they are. The words are asserted unchanged. Text only.
usage: python3 -I reflow_markdown_lvs.py <input> <output (must not exist)> [<width, default 116>]"""
import os, re, sys, textwrap
src, out = sys.argv[1:3]; width = int(sys.argv[3]) if len(sys.argv) > 3 else 116
assert not os.path.exists(out)
text = open(src, encoding='utf-8').read()
assert '```' not in text or text.count('```') % 2 == 0
MARK = re.compile(r'^(\s*)(- |\d+\. )')
res, fence = [], False
for block in re.split(r'(\n\n+)', text):
    if block.startswith('\n') and not block.strip():
        res.append(block); continue
    lines = block.split('\n'); outl = []; cur = None
    def flush():
        global cur
        if cur is not None:
            first, sub, t = cur
            outl.append(textwrap.fill(' '.join(t.split()), width=width, initial_indent=first, subsequent_indent=sub,
                                      break_long_words=False, break_on_hyphens=False))
            cur = None
    for l in lines:
        st = l.lstrip()
        if st.startswith('```'):
            flush(); outl.append(l); fence = not fence; continue
        if fence or st.startswith(('|', '#')) or not st:
            flush(); outl.append(l); continue
        m = MARK.match(l)
        if m:
            flush(); cur = [m.group(1) + m.group(2), ' ' * len(m.group(1) + m.group(2)), l[m.end():]]
        elif cur is None:
            ind = l[:len(l) - len(st)]; cur = [ind, ind, st]
        else:
            cur[2] += ' ' + st
    flush(); res.append('\n'.join(outl))
new = ''.join(res)
assert new.split() == text.split(), 're-flow changed the words'
open(out, 'w', encoding='utf-8').write(new)
body = new.split('\n')
print('written: %d lines, %d bytes | longest line outside tables: %d | words unchanged: True' % (
    new.count('\n'), len(new.encode()), max([len(l) for l in body if not l.lstrip().startswith('|')] or [0])))
