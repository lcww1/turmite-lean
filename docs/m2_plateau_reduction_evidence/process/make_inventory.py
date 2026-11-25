#!/usr/bin/env python3
"""Orchestrator: the evidence inventory in the format of the previous milestone's `evidence_inventory.txt`
(docs/m2_growth_clock_integration_evidence): one line per file of the evidence
directory other than the inventory itself — SHA-256, two spaces, size in bytes, two spaces, path relative to the
directory — sorted by path. Usage: python3 -I make_inventory.py <evidence dir> <out file> [--compare <existing>]"""
import hashlib, os, sys
ev, out = sys.argv[1], sys.argv[2]
assert not os.path.exists(out), 'the output file exists already: ' + out
rows = []
for dp, dn, fn in os.walk(ev):
    for f in fn:
        p = os.path.join(dp, f)
        rel = os.path.relpath(p, ev)
        if rel == 'evidence_inventory.txt': continue
        assert not os.path.islink(p), p
        rows.append((rel, hashlib.sha256(open(p, 'rb').read()).hexdigest(), os.path.getsize(p)))
rows.sort()
text = ''.join('%s  %d  %s\n' % (h, s, rel) for rel, h, s in rows)
open(out, 'w', encoding='utf-8').write(text)
print('inventory: %d lines, %d bytes of evidence, sha256 of the inventory %s' % (len(rows), sum(r[2] for r in rows), hashlib.sha256(text.encode()).hexdigest()))
if '--compare' in sys.argv:
    old = open(sys.argv[sys.argv.index('--compare') + 1], encoding='utf-8').read()
    print('byte-identical to the compared inventory:', old == text)
    if old != text:
        o = {l.split('  ', 2)[2]: l for l in old.splitlines()}; n = {l.split('  ', 2)[2]: l for l in text.splitlines()}
        print('   paths only in the compared one: %d | only now: %d | changed: %s' % (len(set(o) - set(n)), len(set(n) - set(o)), sorted(k for k in o if k in n and o[k] != n[k])))
        print('   same order of the common paths:', [k for k in old.splitlines() if k.split('  ', 2)[2] in n and False] == [] and [l.split('  ', 2)[2] for l in old.splitlines()] == sorted(o))
