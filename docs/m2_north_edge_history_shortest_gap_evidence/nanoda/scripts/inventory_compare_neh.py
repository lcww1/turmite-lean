#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): compare two inventories of the
constants that the two new modules define. (a) The session's: the records of source-declarations.ndjson written by
step 3 of its exporter-and-nanoda chain in the isolated snapshot (JSON lists: kernel name, defining module, kind,
safety, direct dependencies). (b) The subagent's: the lines `#k | kind | module | private=... | inNamespace=... |
deps=[...] | kernel name` of the output of its inventory file. Compared: the sets of kernel names; per name the
kind and the defining module; and the private flag against the `_private.` prefix of the name. The dependency
lists are of different kinds (direct dependencies there, axiom dependencies here) and are not compared.
Reads only; prints counts and every difference.
usage: python3 -I inventory_compare_neh.py <source-declarations.ndjson> <the subagent's inventory output>"""
import json, sys
mine, theirs = {}, {}
for line in open(sys.argv[1], encoding='utf-8'):
    if line.strip():
        r = json.loads(line)
        mine[r[0]] = (r[2], r[1])
for line in open(sys.argv[2], encoding='utf-8'):
    if line.startswith('#'):
        f = [x.strip() for x in line.rstrip('\n').split(' | ')]
        name = f[-1]
        theirs[name] = (f[1], f[2], f[3], f[5])
print('session inventory: %d constants | subagent inventory: %d lines' % (len(mine), len(theirs)))
print('same set of kernel names: %s | only in the session\'s: %d | only in the subagent\'s: %d' % (
    set(mine) == set(theirs), len(set(mine) - set(theirs)), len(set(theirs) - set(mine))))
both = sorted(set(mine) & set(theirs))
kind = sum(1 for n in both if mine[n][0] == theirs[n][0])
mod = sum(1 for n in both if mine[n][1] == theirs[n][1])
priv = sum(1 for n in both if (theirs[n][2] == 'private=true') == n.startswith('_private.'))
print('of the %d common names: same kind %d | same defining module %d | private flag consistent with the name\'s prefix %d' % (len(both), kind, mod, priv))
by = {}
for n in both:
    by.setdefault((mine[n][1].split('.')[-1], mine[n][0], 'private' if n.startswith('_private.') else 'public'), []).append(n)
for k in sorted(by):
    print('   %-18s %-4s %-7s %d' % (k[0], k[1], k[2], len(by[k])))
deps = {}
for n in both:
    deps[theirs[n][3]] = deps.get(theirs[n][3], 0) + 1
print('the subagent\'s dependency lists (as its lines give them): %s' % deps)
aux = [n for n in both if '._proof_' in n or n.split('.')[-1].startswith('_')]
print('names with a generated auxiliary component (._proof_): %d' % len([n for n in both if '._proof_' in n]))
