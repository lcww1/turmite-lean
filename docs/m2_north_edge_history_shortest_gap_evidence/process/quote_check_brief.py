#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): every double-quoted segment of a brief (the odd-numbered pieces after splitting at the ASCII
double quote; the count of quote characters must be even) is looked up, white space collapsed, in the named sources.
usage: python3 -I quote_check_brief.py <brief> <label>=<source file> [<label>=<source file> ...]"""
import re, sys
norm = lambda s: re.sub(r'\s+', ' ', s)
t = norm(open(sys.argv[1], encoding='utf-8').read())
srcs = {}
for spec in sys.argv[2:]:
    k, p = spec.split('=', 1)
    srcs[k] = norm(open(p, encoding='utf-8').read())
parts = t.split('"')
print('double-quote characters: %d (even: %s)' % (len(parts) - 1, (len(parts) - 1) % 2 == 0))
bad = 0
for q in parts[1::2]:
    hit = [k for k, v in srcs.items() if q in v]
    bad += not hit
    print('%-12s %s' % ('/'.join(hit) or 'NOT FOUND', q[:120]))
print('quoted segments: %d | not found in a source: %d' % (len(parts[1::2]), bad))
