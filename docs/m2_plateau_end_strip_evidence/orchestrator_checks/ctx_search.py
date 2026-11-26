#!/usr/bin/env python3
"""Orchestrator: bounded context search. usage: python3 -I ctx_search.py <width> <regex> <file> [<file> ...]
Prints file:line and <width> characters on each side of every case-insensitive match. Refuses closed Replay modules."""
import re, sys
w, rx = int(sys.argv[1]), re.compile(sys.argv[2], re.I)
for p in sys.argv[3:]:
    assert not re.search(r'BlankReplay|ReplayTraversal', p), p
    for n, line in enumerate(open(p, encoding='utf-8', errors='replace').read().split('\n'), 1):
        for m in rx.finditer(line):
            a, b = max(0, m.start() - w), min(len(line), m.end() + w)
            print('%s:%d: …%s…' % (p.rsplit('/', 1)[-1], n, line[a:b]))
