"""derive_r7.py -- a read-only derivation from the Phase 1b runs of record: r7 (base against candidate v2, every case,
both modes) and r8 (base against v1, K17 only, recorded without expectations), compared with r4 (base against v1,
Phase 1). Writes (exclusive create) under A/controls/:
  results_cs_r7.tsv, results_ci_r7.tsv  one row per r7 run (the columns of the r4 tables);
  cross_mode_r7.txt                    per mode: cases per group, runs by kind, base against v2 by outcome with case ids,
                                       refusal classes, the SIMULATED cases, the sources of the archive refusals;
  compare_v1_r4_v2_r7.txt              per mode, every case of r4: v1's outcome and class against v2's (differences one by
                                       one), refusal texts compared with the run folder removed, the cases new in r7;
  k17_table_r7.txt                     every K17 case, per mode: base, v1 (r8) and v2 (r7) outcome and class.
Starts no process."""
import json
import re

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/gka'
V2RUN, V1K17RUN, V1RUN = 'r7', 'r8', 'r4'
ORDER = ['K1', 'K2', 'K3', 'K4', 'K5', 'K6', 'K7', 'K8', 'K9', 'K10', 'K11/K12', 'K13', 'K14', 'K15', 'K16', 'K17', 'X']


def esc(x):
    return str(x).replace('\\', '\\\\').replace('\t', '\\t').replace('\n', '\\n')


def load(mode, run):
    return [json.loads(l) for l in open(f'{A}/controls/guard_{mode}_{run}/out/results.jsonl', encoding='utf-8')]


def oc(r):
    return f'{r["outcome"]}:{r["outcome_detail"]}' if r['outcome'] == 'R' else (
        f'A:{r["created_dir"]}' if r['outcome'] == 'A' else f'?:{r["outcome_detail"]}')


def norm(s):
    return re.sub(r'guard_c[si]_r[0-9]+', '<RUN>', s)


cross, comp, k17 = [], [], []
for mode in ('cs', 'ci'):
    M = mode.upper()
    v2r, v1r, v1k = load(mode, V2RUN), load(mode, V1RUN), load(mode, V1K17RUN)
    cols = ['seq', 'id', 'group', 'version', 'mode', 'kind', 'evidence_given', 'expectation', 'outcome', 'status',
            'class', 'resolved_destination_seen_by_lake', 'created_directory', 'shim_calls', 'snapshot_equal', 'met',
            'mine']
    with open(f'{A}/controls/results_{mode}_{V2RUN}.tsv', 'x', encoding='utf-8') as f:
        f.write('\t'.join(cols) + '\n')
        for r in v2r:
            row = [r['seq'], r['id'], r['group'], r['version'], r['mode'], r['kind'], repr(r['evidence']),
                   r['expected'], r['outcome'], r['code'], r['outcome_detail'] if r['outcome'] == 'R' else '-',
                   repr(r['evidence_seen']) if r['evidence_seen'] is not None else '-', r['created_dir'] or '-',
                   ' | '.join(r['shim']) if r['shim'] else '(none)', r['same'], r['met'], r['mine']]
            f.write('\t'.join(esc(x) for x in row) + '\n')
    cases = {}
    for r in v2r:
        cases.setdefault(r['id'], {'group': r['group'], 'kind': r['kind'], 'mine': r['mine']})[r['version']] = r
    cross.append(f'=== {M} {V2RUN} (base against v2): {len(v2r)} runs, {len(cases)} cases '
                 f'({sum(1 for c in cases.values() if c["mine"])} marked mine)')
    for g in ORDER:
        cs = [c for c in cases.values() if c['group'] == g]
        if not cs:
            continue
        met = sum(1 for c in cs if all(c[v]['met'] for v in ('base', 'cand') if c[v]['met'] is not None)
                  and any(c[v]['met'] is not None for v in ('base', 'cand')))
        notmet = sum(1 for c in cs if any(c[v]['met'] is False for v in ('base', 'cand')))
        act = [r for r in v2r if r['group'] == g and r['kind'] == 'ACTUAL']
        sim = [r for r in v2r if r['group'] == g and r['kind'] == 'SIMULATED']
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
    cross.append(f'--- {M} {V2RUN}: base against v2, by outcome (case ids per group)')
    for key in sorted(cats):
        total = sum(len(v) for v in cats[key].values())
        cross.append(f'  {key}: {total} cases -- ' + ', '.join(
            f'{g} {len(v)}' for g, v in sorted(cats[key].items(), key=lambda x: ORDER.index(x[0]))))
        for g, ids in sorted(cats[key].items(), key=lambda x: ORDER.index(x[0])):
            cross.append(f'      {g}: ' + (f'{len(ids)} cases ({", ".join(ids[:6])}, ...)' if g == 'K5' and len(ids) > 12
                                           else ', '.join(ids)))
    classes = {}
    for r in v2r:
        if r['outcome'] == 'R':
            classes.setdefault(r['version'], {}).setdefault(r['outcome_detail'], 0)
            classes[r['version']][r['outcome_detail']] += 1
    cross.append(f'--- {M} {V2RUN}: refusal classes (runs)')
    for v in ('base', 'cand'):
        cross.append(f'  {"v2" if v == "cand" else v}: ' + ', '.join(f'{k} {n}' for k, n in sorted(classes[v].items())))
    arc = [r for r in v2r if r['version'] == 'cand' and r['outcome'] == 'R' and r['outcome_detail'] == 'archive']
    by_id = [r['id'] for r in arc if 'the directory of the archive' in r['stderr']]
    by_name = [r['id'] for r in arc if 'whose name ends in _evidence, ignoring case' in r['stderr']]
    cross.append(f'--- {M} {V2RUN}: v2 archive refusals {len(arc)}: by the archive identity {len(by_id)}, by the _evidence '
                 f'name {len(by_name)} {by_name}')
    cross.append(f'--- {M} {V2RUN}: SIMULATED cases ({sum(1 for c in cases.values() if c["kind"] == "SIMULATED")}): '
                 + ', '.join(sorted(cid for cid, c in cases.items() if c['kind'] == 'SIMULATED')))
    v1 = {r['id']: r for r in v1r if r['version'] == 'cand'}
    v2 = {r['id']: r for r in v2r if r['version'] == 'cand'}
    b1 = {r['id']: r for r in v1r if r['version'] == 'base'}
    b2 = {r['id']: r for r in v2r if r['version'] == 'base'}

    def key(r):
        return (r['outcome'], r['outcome_detail'] if r['outcome'] == 'R' else r['created_dir'])
    diffs = [cid for cid in v1 if cid in v2 and key(v1[cid]) != key(v2[cid])]
    basediff = [cid for cid in b1 if cid in b2 and oc(b1[cid]) != oc(b2[cid])]
    comp.append(f'=== {M}: v1 ({V1RUN}) against v2 ({V2RUN}), candidate runs: {len(v1)} cases of {V1RUN}, '
                f'{sum(1 for c in v1 if c in v2)} of them in {V2RUN}; missing: {[c for c in v1 if c not in v2]}')
    comp.append(f'  outcome, class or place of acceptance differs: {len(diffs)} cases; the base differs between '
                f'{V1RUN} and {V2RUN}: {len(basediff)} {basediff}')
    for cid in diffs:
        comp.append(f'    {cid}: v1 {oc(v1[cid])} -> v2 {oc(v2[cid])}; v2 expected {v2[cid]["expected"]}, met '
                    f'{v2[cid]["met"]}')
    same_text = [cid for cid in v1 if cid in v2 and cid not in diffs and v1[cid]['outcome'] == 'R'
                 and norm(v1[cid]['stderr']) == norm(v2[cid]['stderr'])]
    other_text = {}
    for cid in v1:
        if cid in v2 and cid not in diffs and v1[cid]['outcome'] == 'R' and norm(v1[cid]['stderr']) != norm(v2[cid]['stderr']):
            other_text.setdefault(v2[cid]['outcome_detail'], []).append(cid)
    comp.append(f'  same outcome and class: refusal text identical once the run folder is removed: {len(same_text)}; '
                f'different: ' + ', '.join(f'{k} {len(v)}' for k, v in sorted(other_text.items())))
    for k, ids in sorted(other_text.items()):
        groups = sorted(set(i.split('.')[0] for i in ids))
        comp.append(f'    {k}: groups {groups}; e.g. {ids[:4]}')
    new = sorted(c for c in v2 if c not in v1)
    comp.append(f'  cases new in {V2RUN} ({len(new)}): ' + ', '.join(new))
    w1 = {r['id']: r for r in v1k if r['version'] == 'cand'}
    bk = {r['id']: r for r in v1k if r['version'] == 'base'}
    k17.append(f'=== {M}: K17 -- base ({V2RUN}) | v1 ({V1K17RUN}, recorded) | v2 ({V2RUN}, expected, met)')
    for cid in [r['id'] for r in v2r if r['version'] == 'cand' and r['group'] == 'K17']:
        b, x, y = b2[cid], w1.get(cid), v2[cid]
        same_base = bk.get(cid) is not None and oc(bk[cid]) == oc(b)
        k17.append(f'  {cid} [{y["kind"]}{", mine" if y["mine"] else ""}]: EVIDENCE {norm(repr(y["evidence"]))} | base '
                   f'{oc(b)}{"" if same_base else " (the base in " + V1K17RUN + " differs)"} | v1 {oc(x) if x else "-"} | '
                   f'v2 {oc(y)} (expected {y["expected"]}, met {y["met"]})')
for name, lines in ((f'cross_mode_{V2RUN}.txt', cross), (f'compare_v1_{V1RUN}_v2_{V2RUN}.txt', comp),
                    (f'k17_table_{V2RUN}.txt', k17)):
    with open(f'{A}/controls/{name}', 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines) + '\n')
print('\n'.join(comp))
print('\n'.join(l for l in cross if 'archive refusals' in l))
