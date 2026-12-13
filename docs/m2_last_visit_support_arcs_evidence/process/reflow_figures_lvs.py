#!/usr/bin/env python3
"""Orchestrator (lvs): re-flow the session's figures file to lines of at most the width. A block is a line that does
not begin with four spaces followed by a non-space, together with the lines after it that do (its continuation); a
line that begins with six spaces is a row of its own (continued at eight). Each block is joined and filled again.
Asserts that the sequence of words is unchanged. Text only.
usage: python3 -I reflow_figures_lvs.py <input> <output (must not exist)> [<width, default 116>]"""
import os, re, sys, textwrap
if len(sys.argv) not in (3, 4): sys.exit(__doc__)
src, out = sys.argv[1:3]; W = int(sys.argv[3]) if len(sys.argv) == 4 else 116
assert not os.path.exists(out)
L = open(src, encoding='utf-8').read().split('\n')
blocks = []
for ln in L:
    prev = blocks[-1] if blocks and blocks[-1] else None
    if ln.strip() == '': blocks.append(None)
    elif re.match(r'^      \S', ln): blocks.append(['row', ln.strip()])
    elif re.match(r'^ {7,}\S', ln) and prev and prev[0] == 'row': prev.append(ln.strip())
    elif re.match(r'^    \S', ln) and prev and prev[0] in ('item', 'cont'): prev.append(ln.strip())
    elif re.match(r'^    \S', ln) and prev and prev[0] == 'row': blocks.append(['cont', ln.strip()])
    else: blocks.append(['item', ln.strip()])
res = []
for b in blocks:
    if b is None: res.append(''); continue
    text = ' '.join(b[1:]); kw = dict(width=W, break_long_words=False, break_on_hyphens=False)
    if b[0] == 'row': res.extend(textwrap.wrap(text, initial_indent='      ', subsequent_indent='        ', **kw))
    elif b[0] == 'cont': res.extend(textwrap.wrap(text, initial_indent='    ', subsequent_indent='    ', **kw))
    else: res.extend(textwrap.wrap(text, subsequent_indent='    ' if re.match(r'^[A-H]\d*\. ', text) else '', **kw))
assert open(src, encoding='utf-8').read().split() == '\n'.join(res).split(), 'words changed'
open(out, 'w', encoding='utf-8').write('\n'.join(res).rstrip('\n') + '\n')
print('blocks %d | output lines %d | longest line %d characters' % (sum(1 for b in blocks if b), len(res), max(len(l) for l in res)))
