"""k18_compact.py -- a read-only compact table of group K18 across both runs of record r10: per case, its kind, the base
and the candidate outcome on each mode, whether every run of it met its expectation, and the longest run time. Writes
(exclusive create) controls/k18_compact_r10.txt under A. Starts no process."""
import json

A = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
     'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/nsc')


def oc(r):
    if r['outcome'] == 'R':
        return 'R:' + r['outcome_detail']
    return 'A' if r['outcome'] == 'A' else '?:' + r['outcome_detail']


per, order = {}, []
for m in ('cs', 'ci'):
    for line in open(f'{A}/controls/guard_{m}_r10/out/results.jsonl', encoding='utf-8'):
        r = json.loads(line)
        if r['group'] != 'K18':
            continue
        if r['id'] not in per:
            per[r['id']] = {'kind': r['kind'], 'mine': r['mine']}
            order.append(r['id'])
        per[r['id']][(m.upper(), r['version'])] = (oc(r), r['met'], r['seconds'])
out = ['K18 compact (r10): id [kind, mine] | CS base -> v4 | CI base -> v4 | every run met | longest run (s)']
counts = {}
for cid in order:
    p = per[cid]
    cells, mets, secs = [], [], []
    for m in ('CS', 'CI'):
        if (m, 'base') in p:
            b, c = p[(m, 'base')], p[(m, 'cand')]
            cells.append(f'{m} {b[0]} -> {c[0]}')
            mets += [b[1], c[1]]
            secs += [b[2], c[2]]
            key = (m, p['kind'])
            counts[key] = counts.get(key, 0) + 1
        else:
            cells.append(f'{m} (not run on this mode)')
    mine = ', mine' if p['mine'] else ''
    out.append(f'{cid} [{p["kind"]}{mine}] | ' + ' | '.join(cells) + f' | met {all(mets)} | {max(secs)}')
out.append('cases per mode and kind: ' + ', '.join(f'{m} {k} {n}' for (m, k), n in sorted(counts.items())))
with open(f'{A}/controls/k18_compact_r10.txt', 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print('\n'.join(out))
