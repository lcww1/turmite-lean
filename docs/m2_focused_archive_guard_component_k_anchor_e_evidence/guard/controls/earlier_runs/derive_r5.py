"""derive_r5.py -- a read-only derivation from the Phase 1b runs: r5 (base against candidate v2, every case, both modes),
r6 (base against v1, K17 only, recorded without expectations) and, for comparison, r4 (base against v1, Phase 1).
Writes (exclusive create) under A/controls/:
  results_cs_r5.tsv, results_ci_r5.tsv  one row per r5 run (the columns of the r4 tables);
  cross_mode_r5.txt                    per mode: cases per group, runs by kind, base against v2 by outcome with case ids,
                                       refusal classes, the SIMULATED cases;
  compare_v1_r4_v2_r5.txt              per mode, every case of r4: v1's outcome and class against v2's, the differences
                                       listed one by one, the cases new in r5;
  k17_table.txt                        every K17 case, per mode: base, v1 (r6) and v2 (r5) outcome and class.
Starts no process."""
import json

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/gka'
ORDER = ['K1', 'K2', 'K3', 'K4', 'K5', 'K6', 'K7', 'K8', 'K9', 'K10', 'K11/K12', 'K13', 'K14', 'K15', 'K16', 'K17', 'X']


def esc(x):
    return str(x).replace('\\', '\\\\').replace('\t', '\\t').replace('\n', '\\n')


def load(mode, run):
    return [json.loads(l) for l in open(f'{A}/controls/guard_{mode}_{run}/out/results.jsonl', encoding='utf-8')]


def oc(r):
    return f'{r["outcome"]}:{r["outcome_detail"]}' if r['outcome'] == 'R' else (
        f'A:{r["created_dir"]}' if r['outcome'] == 'A' else f'?:{r["outcome_detail"]}')


cross, comp, k17 = [], [], []
for mode in ('cs', 'ci'):
    M = mode.upper()
    r5, r4, r6 = load(mode, 'r5'), load(mode, 'r4'), load(mode, 'r6')
    cols = ['seq', 'id', 'group', 'version', 'mode', 'kind', 'evidence_given', 'expectation', 'outcome', 'status',
            'class', 'resolved_destination_seen_by_lake', 'created_directory', 'shim_calls', 'snapshot_equal', 'met',
            'mine']
    with open(f'{A}/controls/results_{mode}_r5.tsv', 'x', encoding='utf-8') as f:
        f.write('\t'.join(cols) + '\n')
        for r in r5:
            row = [r['seq'], r['id'], r['group'], r['version'], r['mode'], r['kind'], repr(r['evidence']),
                   r['expected'], r['outcome'], r['code'], r['outcome_detail'] if r['outcome'] == 'R' else '-',
                   repr(r['evidence_seen']) if r['evidence_seen'] is not None else '-', r['created_dir'] or '-',
                   ' | '.join(r['shim']) if r['shim'] else '(none)', r['same'], r['met'], r['mine']]
            f.write('\t'.join(esc(x) for x in row) + '\n')
    cases = {}
    for r in r5:
        cases.setdefault(r['id'], {'group': r['group'], 'kind': r['kind'], 'mine': r['mine']})[r['version']] = r
    cross.append(f'=== {M} r5 (base against v2): {len(r5)} runs, {len(cases)} cases '
                 f'({sum(1 for c in cases.values() if c["mine"])} marked mine)')
    for g in ORDER:
        cs = [c for c in cases.values() if c['group'] == g]
        if not cs:
            continue
        met = sum(1 for c in cs if all(c[v]['met'] for v in ('base', 'cand') if c[v]['met'] is not None)
                  and any(c[v]['met'] is not None for v in ('base', 'cand')))
        notmet = sum(1 for c in cs if any(c[v]['met'] is False for v in ('base', 'cand')))
        act = [r for r in r5 if r['group'] == g and r['kind'] == 'ACTUAL']
        sim = [r for r in r5 if r['group'] == g and r['kind'] == 'SIMULATED']
        cross.append(f'  {g:8s} cases {len(cs):4d} (mine {sum(1 for c in cs if c["mine"]):3d})  met {met:4d}  not met '
                     f'{notmet}  | ACTUAL runs {len(act)} (met {sum(1 for r in act if r["met"])}, recorded '
                     f'{sum(1 for r in act if r["met"] is None)})  SIMULATED runs {len(sim)} (met '
                     f'{sum(1 for r in sim if r["met"])})')
    cats = {}
    for cid, c in cases.items():
        b, t = c['base'], c['cand']
        key = f'base {b["outcome"]} / v2 {t["outcome"]}'
        if b['outcome'] == t['outcome'] == 'R' and b['stderr'] == t['stderr']:
            key += ' (identical standard error)'
        cats.setdefault(key, {}).setdefault(c['group'], []).append(cid)
    cross.append(f'--- {M} r5: base against v2, by outcome (case ids per group)')
    for key in sorted(cats):
        total = sum(len(v) for v in cats[key].values())
        cross.append(f'  {key}: {total} cases -- ' + ', '.join(
            f'{g} {len(v)}' for g, v in sorted(cats[key].items(), key=lambda x: ORDER.index(x[0]))))
        for g, ids in sorted(cats[key].items(), key=lambda x: ORDER.index(x[0])):
            cross.append(f'      {g}: ' + (f'{len(ids)} cases ({", ".join(ids[:6])}, ...)' if g == 'K5' and len(ids) > 12
                                           else ', '.join(ids)))
    classes = {}
    for r in r5:
        if r['outcome'] == 'R':
            classes.setdefault(r['version'], {}).setdefault(r['outcome_detail'], 0)
            classes[r['version']][r['outcome_detail']] += 1
    cross.append(f'--- {M} r5: refusal classes (runs)')
    for v in ('base', 'cand'):
        cross.append(f'  {"v2" if v == "cand" else v}: ' + ', '.join(f'{k} {n}' for k, n in sorted(classes[v].items())))
    cross.append(f'--- {M} r5: SIMULATED cases ({sum(1 for c in cases.values() if c["kind"] == "SIMULATED")}): '
                 + ', '.join(sorted(cid for cid, c in cases.items() if c['kind'] == 'SIMULATED')))
    # v1 (r4) against v2 (r5), candidate runs, every case of r4
    v1 = {r['id']: r for r in r4 if r['version'] == 'cand'}
    v2 = {r['id']: r for r in r5 if r['version'] == 'cand'}
    b4 = {r['id']: r for r in r4 if r['version'] == 'base'}
    b5 = {r['id']: r for r in r5 if r['version'] == 'base'}
    diffs = [cid for cid in v1 if cid in v2 and (v1[cid]['outcome'], v1[cid]['outcome_detail'] if v1[cid]['outcome'] == 'R'
                                                   else '') != (v2[cid]['outcome'], v2[cid]['outcome_detail']
                                                                if v2[cid]['outcome'] == 'R' else '')]
    adiff = [cid for cid in v1 if cid in v2 and v1[cid]['outcome'] == v2[cid]['outcome'] == 'A'
             and v1[cid]['created_dir'] != v2[cid]['created_dir']]
    basediff = [cid for cid in b4 if cid in b5 and oc(b4[cid]) != oc(b5[cid])]
    comp.append(f'=== {M}: v1 (r4) against v2 (r5), candidate runs: {len(v1)} cases of r4, {sum(1 for c in v1 if c in v2)}'
                f' of them in r5; cases of r4 missing in r5: {[c for c in v1 if c not in v2]}')
    comp.append(f'  outcome or class differs: {len(diffs)} cases; accepted in both at a different place: {len(adiff)};'
                f' the base differs between r4 and r5: {len(basediff)} {basediff}')
    for cid in diffs:
        comp.append(f'    {cid}: v1 {oc(v1[cid])} -> v2 {oc(v2[cid])}; v2 expected {v2[cid]["expected"]}, met '
                    f'{v2[cid]["met"]}; v2 stderr[0] {v2[cid]["stderr"].splitlines()[0][:150] if v2[cid]["stderr"] else ""!r}')
    reasons = {}
    for cid in v1:
        if cid in v2 and cid not in diffs and v1[cid]['outcome'] == 'R' and v1[cid]['stderr'] != v2[cid]['stderr']:
            reasons.setdefault(v2[cid]['outcome_detail'], []).append(cid)
    comp.append(f'  same outcome and class, different refusal text: ' + ', '.join(f'{k} {len(v)}' for k, v in
                                                                              sorted(reasons.items())))
    new = sorted(c for c in v2 if c not in v1)
    comp.append(f'  cases new in r5 ({len(new)}): ' + ', '.join(new))
    # K17: base, v1 (r6), v2 (r5)
    w1 = {r['id']: r for r in r6 if r['version'] == 'cand'}
    b6 = {r['id']: r for r in r6 if r['version'] == 'base'}
    k17.append(f'=== {M}: K17 -- base (r5) | v1 (r6, recorded) | v2 (r5, expected, met)')
    for cid in [r['id'] for r in r5 if r['version'] == 'cand' and r['group'] == 'K17']:
        b, x, y = b5[cid], w1.get(cid), v2[cid]
        same_base = b6.get(cid) is not None and oc(b6[cid]) == oc(b)
        k17.append(f'  {cid} [{y["kind"]}{", mine" if y["mine"] else ""}]: EVIDENCE {y["evidence"]!r} | base {oc(b)}'
                   f'{"" if same_base else " (r6 base differs: " + (oc(b6[cid]) if cid in b6 else "absent") + ")"} | '
                   f'v1 {oc(x) if x else "-"} | v2 {oc(y)} (expected {y["expected"]}, met {y["met"]})')
for name, lines in (('cross_mode_r5.txt', cross), ('compare_v1_r4_v2_r5.txt', comp), ('k17_table.txt', k17)):
    with open(f'{A}/controls/{name}', 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines) + '\n')
print('\n'.join(comp))
print('\n'.join(l.replace('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-'
                          'handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/gka/controls/', '<C>/')
                for l in k17))
