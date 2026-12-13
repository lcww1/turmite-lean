#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): compare each row of the focused driver's declarations table (its defining module and kind)
and each name of its audit transcript with the session's own inventory by defining module (the nanoda check's
coverage/source-declarations.ndjson, made from the fresh objects of the isolated snapshot). Text only; reads three
files, writes nothing.
usage: python3 -I rows_vs_inventory_lvs.py <the focused driver's kernel axiom audit transcript> <its kernel declarations table>"""
import collections, hashlib, json, os, re, sys, time
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
inv_p = SP + 'lvs_nanoda_record/coverage/source-declarations.ndjson'
tr_p, tab_p = sys.argv[1], sys.argv[2]
print('written %s GMT' % time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime()))
for p in (inv_p, tr_p, tab_p):
    b = open(p, 'rb').read()
    print('%s: %d bytes, sha256 %s' % (os.path.basename(p), len(b), hashlib.sha256(b).hexdigest()))
mine = {}
for l in open(inv_p, encoding='utf-8'):
    if l.strip():
        r = json.loads(l)
        mine[r[0]] = (r[1], r[2], r[3])
print('records of the session\'s inventory:', len(mine))
trans, deps = [], {}
for l in open(tr_p, encoding='utf-8'):
    m = re.match(r"^'(.+)' depends on axioms: \[(.*)\]$", l.rstrip('\n'))
    m0 = re.match(r"^'(.+)' does not depend on any axioms$", l.rstrip('\n'))
    if m:
        trans.append(m.group(1)); deps[m.group(1)] = m.group(2)
    elif m0:
        trans.append(m0.group(1)); deps[m0.group(1)] = '(does not depend on any axioms)'
    elif l.strip():
        print('OTHER LINE of the transcript:', l[:120].rstrip('\n'))
tab = [l.split(' ') for l in open(tab_p, encoding='utf-8') if l.startswith('I ')]
def dec(field):
    out = []
    for p in field.split('/')[1:]:
        k, v = p.split(':', 1)
        out.append(bytes.fromhex(v).decode() if k == 's' else v)
    return '.'.join(out)
print('names in the transcript: %d (distinct %d) | rows of the table: %d' % (len(trans), len(set(trans)), len(tab)))
print('dependency lists in the transcript:', dict(collections.Counter(deps.values())))
assert len(trans) == len(tab)
bad = 0
for i, (name, row) in enumerate(zip(trans, tab)):
    assert int(row[1]) == i
    mod, kind = dec(row[3]), row[2]
    m = mine.get(name)
    if not (m is not None and m[0] == mod and m[1] == kind):
        bad += 1
        print('DIFFERS row', i, name[-70:], mod, kind, m)
print('rows 0..%d compared with the session\'s inventory (name by transcript order, module and kind by table row): differing rows %d' % (len(tab) - 1, bad))
print('table rows by defining module:', dict(collections.Counter(dec(r[3]).rsplit('.', 1)[-1] for r in tab)))
print('the session\'s inventory by defining module:', dict(collections.Counter(v[0].rsplit('.', 1)[-1] for v in mine.values())))
for n in sorted(k for k in trans if not k.startswith('_private.')):
    i = trans.index(n)
    print('   not private: %s | table row %d | table module %s | the session\'s inventory: %s %s %s' % (
        n.rsplit('.PlateauLastVisitSupportArcs.', 1)[1], i, dec(tab[i][3]).rsplit('.', 1)[1], mine[n][0].rsplit('.', 1)[1], mine[n][1], mine[n][2]))
