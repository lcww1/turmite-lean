#!/usr/bin/env python3
"""Orchestrator (agv): compare the export roots and the inventory by defining module of the session's nanoda check
(its coverage/focused-roots.txt and coverage/source-declarations.ndjson, made from the fresh objects of the isolated
snapshot) with the subagent's own inventory output (lines `CONST <kernel name> | kind <kind> | module <module> |
private true|false | ...`, made with its own Lean file). Text only; reads three files, writes nothing.
usage: python3 -I roots_vs_subagent_inventory_agv.py <focused-roots.txt> <source-declarations.ndjson> <the subagent's inventory output>"""
import collections, hashlib, json, os, re, sys, time
roots_p, src_p, inv_p = sys.argv[1:4]
roots = [l for l in open(roots_p, encoding='utf-8').read().split('\n') if l]
inv = {}
for l in open(inv_p, encoding='utf-8').read().split('\n'):
    m = re.match(r'CONST (\S+) \| kind (\S+) \| module (\S+) \| private (true|false) \|', l)
    if m:
        inv[m.group(1)] = (m.group(2), m.group(3), 'private' if m.group(4) == 'true' else 'public')
    elif l.startswith('CONST'):
        print('UNPARSED CONST LINE:', l[:120])
mine = {}
for l in open(src_p, encoding='utf-8'):
    if l.strip():
        r = json.loads(l); mine[r[0]] = (r[2], r[1], r[3])
for p in (roots_p, src_p, inv_p):
    b = open(p, 'rb').read()
    print('%s: %d bytes, sha256 %s, modified %s GMT' % (os.path.basename(p), len(b), hashlib.sha256(b).hexdigest(), time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime(os.path.getmtime(p)))))
print("export roots: %d (distinct %d) | names in the subagent's inventory output: %d | records of the session's source-declarations file: %d" % (len(roots), len(set(roots)), len(inv), len(mine)))
print("roots = the subagent's inventory names, as sets: %s | roots = the session's declarations, as sets: %s" % (set(roots) == set(inv), set(roots) == set(mine)))
print('only among the roots: %s | only in the subagent\'s inventory: %s' % (sorted(set(roots) - set(inv)), sorted(set(inv) - set(roots))))
print('names whose kind or defining module differs between the two inventories: %s' % [n for n in inv if n in mine and (inv[n][0] != mine[n][0] or inv[n][1] != mine[n][1])])
print("the subagent's inventory by (module, visibility): %s" % dict(sorted(collections.Counter((v[1].rsplit('.', 1)[1], v[2]) for v in inv.values()).items())))
print("the session's inventory by (module, private name or not): %s" % dict(sorted(collections.Counter((v[1].rsplit('.', 1)[1], 'private' if n.startswith('_private.') else 'public') for n, v in mine.items()).items())))
print("the subagent's inventory output was written before the session's roots file: %s" % (os.path.getmtime(inv_p) < os.path.getmtime(roots_p)))
for n in sorted(roots):
    kind = 'private' if n.startswith('_private.') else ('generated auxiliary' if '._proof_' in n else 'public')
    print('   %-20s %-12s %s' % (kind, mine[n][1].rsplit('.', 1)[1], n))
