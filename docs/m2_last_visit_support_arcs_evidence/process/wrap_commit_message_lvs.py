#!/usr/bin/env python3
"""Orchestrator (lvs): re-wrap, at word boundaries, the lines of a filled text of mine that are longer than <width>
characters and are quotations of the commission (after leading spaces the line begins with an ASCII double quote);
continuation lines get the same leading spaces. Report every other line over <width> characters (a line beginning
with `Attribution: ` is the standing formula and is exempt; table lines, which begin with `|` after spaces, are
exempt). The words are not changed: the script asserts that the text with all white space removed is the same
before and after.
usage: python3 -I wrap_commit_message_lvs.py <filled text> <output file (must not exist)> [<width, default 88>]"""
import os, sys, textwrap
if len(sys.argv) not in (3, 4):
    sys.exit(__doc__)
src, out = sys.argv[1:3]
W = int(sys.argv[3]) if len(sys.argv) == 4 else 88
assert not os.path.exists(out), 'exists already'
t = open(src, encoding='utf-8').read()
res = []
for line in t.split('\n'):
    body = line.lstrip(' ')
    ind = line[:len(line) - len(body)]
    if len(line) > W and body.startswith('"'):
        res.extend(textwrap.wrap(body, width=W, initial_indent=ind, subsequent_indent=ind,
                                 break_long_words=False, break_on_hyphens=False))
    else:
        res.append(line)
u = '\n'.join(res)
assert ''.join(t.split()) == ''.join(u.split())
open(out, 'w', encoding='utf-8').write(u)
over = [(i + 1, len(l)) for i, l in enumerate(res)
        if len(l) > W and not l.startswith('Attribution: ') and not l.lstrip(' ').startswith('|')]
print('written %s: %d lines, %d bytes | lines over %d (attribution line and table lines exempt): %s' % (
    out.replace('/private/tmp/claude-501/s/287161708042/scratchpad/', 'SP/'), len(res) - (1 if res[-1] == '' else 0),
    len(u.encode('utf-8')), W, over))
