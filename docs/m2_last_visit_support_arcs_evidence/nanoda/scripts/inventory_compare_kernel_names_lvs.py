#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): compare the inventory of the session's exporter-and-nanoda
chain (coverage/source-declarations.ndjson: one JSON array per constant: kernel name, defining module, kind, ...)
with the subagent's own inventory output (blocks `CONSTANT <kernel name>` followed by indented `field: value`
lines), by kernel name, kind, defining module and private flag. Text only; reads two files; writes nothing.
(This replaces my first comparison script, which compared two different forms of the names.)
usage: python3 -I inventory_compare_kernel_names_lvs.py <source-declarations.ndjson> <the subagent's inventory output>"""
import hashlib, json, re, sys
a, b = sys.argv[1:3]
for p in (a, b):
    d = open(p, 'rb').read()
    print('%s: %d bytes, sha256 %s' % (p.split('/scratchpad/')[-1], len(d), hashlib.sha256(d).hexdigest()))
mine = {}
for line in open(a, encoding='utf-8'):
    if line.strip():
        r = json.loads(line); mine[r[0]] = (r[2], r[1])
theirs = {}
for blk in re.split(r'^CONSTANT ', open(b, encoding='utf-8').read(), flags=re.M)[1:]:
    lines = blk.split('\n'); f = {}
    for l in lines[1:]:
        m = re.match(r'\s+([^:]+): (.*)', l)
        if m: f[m.group(1)] = m.group(2)
    theirs[lines[0].strip()] = f
print('session chain: %d kernel names | subagent inventory: %d CONSTANT blocks' % (len(mine), len(theirs)))
print('same set of kernel names: %s | only the session\'s %d | only the subagent\'s %d' % (
    set(mine) == set(theirs), len(set(mine) - set(theirs)), len(set(theirs) - set(mine))))
both = sorted(set(mine) & set(theirs))
print('of the %d common names: same kind %d | same defining module %d | private flag consistent with the _private. prefix %d' % (
    len(both), sum(1 for n in both if {'theorem': 'thm'}.get(theirs[n].get('kind'), theirs[n].get('kind')) == mine[n][0]),
    sum(1 for n in both if theirs[n].get('module') == mine[n][1]),
    sum(1 for n in both if (theirs[n].get('private') == 'true') == n.startswith('_private.'))))
by = {}
for n in both:
    k = (mine[n][1].split('.')[-1], mine[n][0], 'private' if n.startswith('_private.') else 'public', 'generated' if '._proof_' in n else 'declared')
    by[k] = by.get(k, 0) + 1
for k in sorted(by):
    print('   %-12s %-4s %-8s %-9s %d' % (k + (by[k],)))
deps = {}
for n in both:
    d = theirs[n].get('dependencies (collectAxioms)'); deps[d] = deps.get(d, 0) + 1
print('the subagent\'s dependency lists (as its lines give them):', deps)
