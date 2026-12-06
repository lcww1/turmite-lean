#!/usr/bin/env python3
"""Orchestrator (lrs): compare the export roots of the session's nanoda check with the constant names of the
subagent's own inventory of its first phase (made with its own Lean file before the session's check ran). Text only.
usage: python3 -I roots_vs_phase1_inventory_lrs.py <focused-roots.txt> <the subagent's inventory output>"""
import hashlib, os, sys, time
roots_p, inv_p = sys.argv[1], sys.argv[2]
roots = [l for l in open(roots_p, encoding='utf-8').read().split('\n') if l]
inv = [l[len('CONSTANT '):].split(' | ')[0] for l in open(inv_p, encoding='utf-8').read().split('\n') if l.startswith('CONSTANT ')]
for p in (roots_p, inv_p):
    b = open(p, 'rb').read()
    print('%s: %d bytes, sha256 %s, modified %s GMT' % (os.path.basename(p), len(b), hashlib.sha256(b).hexdigest(),
          time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime(os.path.getmtime(p)))))
print('export roots: %d (distinct %d) | names in the inventory output: %d (distinct %d)' % (len(roots), len(set(roots)), len(inv), len(set(inv))))
print('equal as sets:', set(roots) == set(inv))
print('only among the roots:', sorted(set(roots) - set(inv)))
print('only in the inventory:', sorted(set(inv) - set(roots)))
print('the inventory was written before the roots file:', os.path.getmtime(inv_p) < os.path.getmtime(roots_p))
for n in sorted(roots):
    kind = 'private' if n.startswith('_private.') else ('generated auxiliary' if '._proof_' in n else 'public')
    print('   %-20s %s' % (kind, n))
