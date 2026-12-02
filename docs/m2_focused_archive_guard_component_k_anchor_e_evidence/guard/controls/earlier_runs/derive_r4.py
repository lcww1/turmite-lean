"""derive_r4.py -- a read-only derivation from the runs of record r4 (A/controls/guard_cs_r4/out/results.jsonl and
A/controls/guard_ci_r4/out/results.jsonl). Writes (exclusive create) A/controls/results_cs_r4.tsv and
A/controls/results_ci_r4.tsv (one row per run: seq, id, group, version, mode, ACTUAL or SIMULATED, the EVIDENCE given,
expectation, outcome, status, class, resolved destination = the EVIDENCE the lake shim saw, created directory, shim calls,
snapshot equality, met, mine) and A/controls/cross_mode_r4.txt (per mode: cases per group, runs by kind, base against
candidate by outcome with the case ids, refusal classes, the base's K14 records). Starts no process."""
import json

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/gka'
ORDER = ['K1', 'K2', 'K3', 'K4', 'K5', 'K6', 'K7', 'K8', 'K9', 'K10', 'K11/K12', 'K13', 'K14', 'K15', 'K16', 'X']


def esc(x):
    return str(x).replace('\\', '\\\\').replace('\t', '\\t').replace('\n', '\\n')


out = []
for mode in ('cs', 'ci'):
    recs = [json.loads(l) for l in open(f'{A}/controls/guard_{mode}_r4/out/results.jsonl', encoding='utf-8')]
    cols = ['seq', 'id', 'group', 'version', 'mode', 'kind', 'evidence_given', 'expectation', 'outcome', 'status',
            'class', 'resolved_destination_seen_by_lake', 'created_directory', 'shim_calls', 'snapshot_equal', 'met',
            'mine']
    with open(f'{A}/controls/results_{mode}_r4.tsv', 'x', encoding='utf-8') as f:
        f.write('\t'.join(cols) + '\n')
        for r in recs:
            row = [r['seq'], r['id'], r['group'], r['version'], r['mode'], r['kind'], repr(r['evidence']),
                   r['expected'], r['outcome'], r['code'], r['outcome_detail'] if r['outcome'] == 'R' else '-',
                   repr(r['evidence_seen']) if r['evidence_seen'] is not None else '-', r['created_dir'] or '-',
                   ' | '.join(r['shim']) if r['shim'] else '(none)', r['same'], r['met'], r['mine']]
            f.write('\t'.join(esc(x) for x in row) + '\n')
    M = mode.upper()
    cases = {}
    for r in recs:
        cases.setdefault(r['id'], {'group': r['group'], 'kind': r['kind'], 'mine': r['mine']})[r['version']] = r
    out.append(f'=== {M} r4: {len(recs)} runs, {len(cases)} cases '
               f'({sum(1 for c in cases.values() if c["mine"])} of them marked mine)')
    for g in ORDER:
        cs = [c for c in cases.values() if c['group'] == g]
        if not cs:
            continue
        met = sum(1 for c in cs if all(c[v]['met'] for v in ('base', 'cand') if c[v]['met'] is not None)
                  and any(c[v]['met'] is not None for v in ('base', 'cand')))
        notmet = sum(1 for c in cs if any(c[v]['met'] is False for v in ('base', 'cand')))
        act = [r for r in recs if r['group'] == g and r['kind'] == 'ACTUAL']
        sim = [r for r in recs if r['group'] == g and r['kind'] == 'SIMULATED']
        out.append(f'  {g:8s} cases {len(cs):4d} (mine {sum(1 for c in cs if c["mine"]):3d})  met {met:4d}  not met '
                   f'{notmet}  | ACTUAL runs {len(act)} (met {sum(1 for r in act if r["met"])}, recorded '
                   f'{sum(1 for r in act if r["met"] is None)})  SIMULATED runs {len(sim)} (met '
                   f'{sum(1 for r in sim if r["met"])})')
    cats = {}
    for cid, c in cases.items():
        b, t = c['base'], c['cand']
        key = f'base {b["outcome"]} / candidate {t["outcome"]}'
        if b['outcome'] == t['outcome'] == 'R' and b['stderr'] == t['stderr']:
            key += ' (identical standard error)'
        cats.setdefault(key, {}).setdefault(c['group'], []).append(cid)
    out.append(f'--- {M} r4: base against candidate, by outcome (case ids per group)')
    for key in sorted(cats):
        total = sum(len(v) for v in cats[key].values())
        out.append(f'  {key}: {total} cases -- ' + ', '.join(f'{g} {len(v)}' for g, v in
                                                          sorted(cats[key].items(), key=lambda x: ORDER.index(x[0]))))
        for g, ids in sorted(cats[key].items(), key=lambda x: ORDER.index(x[0])):
            if g == 'K5' and len(ids) > 12:
                out.append(f'      {g}: {len(ids)} cases ({", ".join(ids[:6])}, ...)')
            else:
                out.append(f'      {g}: {", ".join(ids)}')
    classes = {}
    for r in recs:
        if r['outcome'] == 'R':
            classes.setdefault(r['version'], {}).setdefault(r['outcome_detail'], 0)
            classes[r['version']][r['outcome_detail']] += 1
    out.append(f'--- {M} r4: refusal classes (runs)')
    for v in ('base', 'cand'):
        out.append(f'  {v}: ' + ', '.join(f'{k} {n}' for k, n in sorted(classes[v].items())))
    out.append(f'--- {M} r4: the base on K14 (recorded, no expectation)')
    for cid, c in cases.items():
        if c['group'] == 'K14':
            b = c['base']
            last = b['stderr'].splitlines()[-1] if b['stderr'] else ''
            out.append(f'  {cid}: {b["outcome"]}:{b["outcome_detail"]} exit {b["code"]}; stderr[-1] {last[:110]!r}')
    sims = sorted(cid for cid, c in cases.items() if c['kind'] == 'SIMULATED')
    out.append(f'--- {M} r4: SIMULATED cases ({len(sims)}): ' + ', '.join(sims))
with open(f'{A}/controls/cross_mode_r4.txt', 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print('\n'.join(l for l in out if not l.startswith('      ')))
