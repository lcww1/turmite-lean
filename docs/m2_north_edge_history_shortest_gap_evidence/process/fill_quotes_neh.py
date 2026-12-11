#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): fill the commission's words into a text of mine by script (I never retype them).
usage: python3 -I fill_quotes_neh.py <template> <output file (must not exist)> [KEY=VALUE ...]
Placeholders: {{n}} = line n of the commission copy (1..56), stripped; {{n|prefix|suffix}} = the part of line n from
the first occurrence of prefix to the end of the first occurrence of suffix at or after it. Each becomes the
quotation between two ASCII double quotes. @@KEY@@ is replaced by VALUE (each KEY must occur). Text only."""
import re, sys
COMM = '/private/tmp/claude-501/s/287161708042/scratchpad/review_neh/commission_neh_source_copy.txt'
L = open(COMM, encoding='utf-8').read().split('\n')
tpl, out = sys.argv[1], sys.argv[2]
t = open(tpl, encoding='utf-8').read()
for kv in sys.argv[3:]:
    k, v = kv.split('=', 1)
    assert t.count('@@' + k + '@@') >= 1, k
    t = t.replace('@@' + k + '@@', v)
assert '@@' not in t, 'unfilled @@ placeholder'
n = 0
def sub(m):
    global n
    n += 1
    a, pre, suf = int(m.group(1)), m.group(2), m.group(3)
    assert 1 <= a <= 56, a
    line = L[a - 1]
    if pre is None:
        q = line.strip()
    else:
        i = line.index(pre)
        j = line.index(suf, i) + len(suf)
        assert j >= i + len(pre), (a, pre, suf)
        q = line[i:j]
    assert q and '"' not in q
    return '"' + q + '"'
t2 = re.sub(r'\{\{(\d+)(?:\|([^|{}]+)\|([^|{}]+))?\}\}', sub, t)
assert '{{' not in t2 and '}}' not in t2, 'unfilled placeholder'
open(out, 'x', encoding='utf-8').write(t2)
print('placeholders filled: %d | output lines %d, bytes %d' % (n, t2.count('\n'), len(t2.encode())))
