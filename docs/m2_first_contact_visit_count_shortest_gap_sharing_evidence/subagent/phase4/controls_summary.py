"""Phase 4: summarise the Phase 2 controls table (text processing only; starts no process).

Usage: python3 -I controls_summary.py <results.txt>
"""
import hashlib
import sys

path = sys.argv[1]
data = open(path, 'rb').read()
print('file:', path)
print('bytes:', len(data), 'sha256:', hashlib.sha256(data).hexdigest())
lines = data.decode('utf-8').split('\n')
if lines and lines[-1] == '':
    lines = lines[:-1]
header = lines[0].split('\t')
print('header:', header)
rows = [l.split('\t') for l in lines[1:]]
print('rows:', len(rows))
by_kind = {}
mismatch = []
report_rows = []
for r in rows:
    if len(r) != len(header):
        print('MALFORMED ROW:', r[:2])
        continue
    control, kind, command, ex, required, diag = r
    by_kind.setdefault(kind, {}).setdefault(required.split(' ')[0], []).append((control, ex))
    req = required.strip()
    if req == 'pass':
        ok = ex == '0'
    elif req.startswith('fail'):
        rules = req[len('fail'):].strip().split(' or ')
        rules = [x.strip() for x in rules if x.strip()]
        first = diag.split(':')[0].strip() if diag else ''
        ok = ex == '1' and (not rules or first in rules)
    elif req.startswith('exit 2'):
        ok = ex == '2'
    elif req.startswith('report'):
        ok = True
        report_rows.append((control, kind, ex, diag[:160]))
    else:
        ok = None
    if ok is not True:
        mismatch.append((control, kind, ex, req, diag[:120]))
for kind in sorted(by_kind):
    for req in sorted(by_kind[kind]):
        items = by_kind[kind][req]
        exits = sorted(set(e for _, e in items))
        print('kind', kind, '| required', req, '|', len(items), 'rows | exit statuses', exits)
print('required values seen:', sorted(set(r[4] for r in rows if len(r) == len(header))))
print('rows not as required (or with an unrecognised requirement):', len(mismatch))
for m in mismatch:
    print('  ', m)
print('report rows:', len(report_rows))
for rr in report_rows:
    print('  ', rr)
print('control ids:', ' '.join(r[0] for r in rows))
