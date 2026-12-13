#!/usr/bin/env python3
"""Orchestrator (lvs): wrap, at word boundaries, EVERY line of a filled text of mine that is longer than <width>
characters. In the source each paragraph, list item, statement line and quotation is ONE line; a wrapped line's
continuation lines get the line's own leading spaces, plus two more when the line is a list item (`- ` after the
leading spaces). A line beginning with `Attribution: ` or `Co-Authored-By: ` is a standing trailer and is left as it
is. The words are not changed: the text with all white space removed is asserted the same before and after, and the
number of blank lines too.
usage: python3 -I wrap_message_lines_lvs.py <filled text> <output file (must not exist)> [<width, default 88>]"""
import os, sys, textwrap
if len(sys.argv) not in (3, 4):
    sys.exit(__doc__)
src, out = sys.argv[1:3]
W = int(sys.argv[3]) if len(sys.argv) == 4 else 88
assert not os.path.exists(out), 'exists already'
t = open(src, encoding='utf-8').read()
res = []
assert len(t.split('\n')[0]) <= W and t.split('\n')[1] == '', 'the subject is one line of at most the width, followed by a blank line'
for line in t.split('\n'):
    body = line.lstrip(' ')
    ind = line[:len(line) - len(body)]
    if len(line) > W and not body.startswith(('Attribution: ', 'Co-Authored-By: ')):
        sub = ind + ('  ' if body.startswith('- ') else '')
        res.extend(textwrap.wrap(body, width=W, initial_indent=ind, subsequent_indent=sub,
                                 break_long_words=False, break_on_hyphens=False))
    else:
        res.append(line)
u = '\n'.join(res)
assert ''.join(t.split()) == ''.join(u.split())
assert sum(1 for l in t.split('\n') if not l.strip()) == sum(1 for l in res if not l.strip())
open(out, 'w', encoding='utf-8').write(u)
over = [(i + 1, len(l)) for i, l in enumerate(res) if len(l) > W and not l.startswith(('Attribution: ', 'Co-Authored-By: '))]
print('written: %d lines, %d bytes | subject line: %d characters | lines over %d (trailers exempt): %s' % (
    len(res) - (1 if res and res[-1] == '' else 0), len(u.encode()), len(res[0]), W, over))
