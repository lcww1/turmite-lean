#!/usr/bin/env python3
"""Orchestrator (ssc): where two names stand that inherited_check_ssc.py reports as "NOT FOUND AS A DECLARATION".
That tool finds a name only after a declaration keyword at the head of a line; it does not see a structure field
or a declaration behind an attribute. This script lists, over the same list of Lean files (no closed Replay
module), the lines at whose head the name stands, with or without a keyword, an attribute or a namespace prefix.
Reads only; text processing only.
usage: python3 -I inherited_look_rows_ssc.py <list file> <name> [<name> ...]"""
import re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
files = [l.strip() for l in open(sys.argv[1], encoding='utf-8') if l.strip()]
assert all('Replay' not in f for f in files), 'closed module in the list'
print('files in the list:', len(files))
for name in sys.argv[2:]:
    pat = re.compile(r'^\s*(?:(?:private|protected|@\[[^\]]*\])\s+)*(?:theorem|lemma|def)?\s*(?:[\w.]+\.)?'
                     + re.escape(name) + r'\b(?!\s*[,)\]])')
    hits = []
    for f in files:
        for i, line in enumerate(open(REPO + f, encoding='utf-8').read().split('\n'), 1):
            if pat.match(line):
                hits.append('%s:%d: %s' % (f, i, line.strip()[:120]))
    print(name, '| lines at whose head it stands:', len(hits))
    for h in hits:
        print('   ', h)
