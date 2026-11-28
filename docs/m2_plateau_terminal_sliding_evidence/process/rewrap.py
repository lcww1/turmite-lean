#!/usr/bin/env python3
"""Orchestrator: rewrap, to a width, the paragraphs or list items of one of my own scratch texts that contain a line
longer than that width (or one of the given line numbers). Words are unchanged: the script checks that the text is the
same after collapsing whitespace. Usage: python3 -I rewrap.py <file> <width> [line numbers ...]"""
import re, sys, textwrap
path, width = sys.argv[1], int(sys.argv[2])
extra = {int(a) for a in sys.argv[3:]}
L = open(path, encoding='utf-8').read().split('\n')
item = re.compile(r'^(\s*)(- |\d+\. )')
def block_of(i):
    a = i
    while a > 0 and L[a].strip() and not item.match(L[a]) and L[a - 1].strip() and not L[a - 1].startswith(('#', '```', '|')):
        a -= 1
    b = i + 1
    while b < len(L) and L[b].strip() and not item.match(L[b]) and not L[b].startswith(('#', '```', '|')):
        b += 1
    return a, b
todo = sorted({i for i, l in enumerate(L) if len(l) > width} | {n - 1 for n in extra})
done = set(); out = list(L); shift = 0; blocks = []
for i in todo:
    a, b = block_of(i)
    if (a, b) not in blocks: blocks.append((a, b))
for a, b in sorted(blocks, reverse=True):
    first = L[a]
    m = item.match(first)
    ind1 = (m.group(1) + m.group(2)) if m else re.match(r'^\s*', first).group(0)
    ind2 = (' ' * len(ind1)) if m else ind1
    if b - a > 1 and not m:
        ind2 = re.match(r'^\s*', L[a + 1]).group(0)
    words = ' '.join(s.strip() for s in ([first[len(ind1):]] + L[a + 1:b]))
    new = textwrap.wrap(words, width=width, initial_indent=ind1, subsequent_indent=ind2, break_long_words=False, break_on_hyphens=False)
    out[a:b] = new
before = re.sub(r'\s+', ' ', '\n'.join(L)); after = re.sub(r'\s+', ' ', '\n'.join(out))
assert before == after, 'words changed'
open(path, 'w', encoding='utf-8').write('\n'.join(out))
print('%s: %d block(s) rewrapped; longest line now %d' % (path.rsplit('/', 1)[-1], len(blocks), max(len(l) for l in out)))
