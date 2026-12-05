#!/usr/bin/env python3
"""Orchestrator: where a declaration stands, among the NAMED Lean files of a list (one repository-relative path per
line; the list is built without the closed Replay modules). Prints file:line and the declaration's head (up to the
line that holds ':=' or 'where', at most N lines). Reads only; text processing only.
usage: python3 -I where_decl.py <list file> <max lines> <name> [<name> ...]"""
import re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
lst, n, names = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
files = [l.strip() for l in open(lst, encoding='utf-8') if l.strip()]
assert all('Replay' not in f for f in files)
src = {f: open(REPO + f, encoding='utf-8').read().split('\n') for f in files}
for name in names:
    pat = re.compile(r'^(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+' + re.escape(name) + r"(?![\w'.])")
    hits = 0
    for f in files:
        for i, line in enumerate(src[f]):
            if pat.match(line):
                hits += 1
                print('== %s  %s:%d' % (name, f, i + 1))
                for j in range(i, min(i + n, len(src[f]))):
                    print('   ' + src[f][j][:200])
                    if ':=' in src[f][j] or src[f][j].rstrip().endswith('where'):
                        break
    if not hits:
        print('== %s  NOT FOUND' % name)
