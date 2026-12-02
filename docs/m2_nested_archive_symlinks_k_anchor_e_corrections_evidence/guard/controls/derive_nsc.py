"""derive_nsc.py -- a read-only derivation from the runs of record r10 (base = the placed script of c03ea00f, v2;
candidate v4; every case of r7 and group K18; CS and CI) and the r7 tables of the previous milestone (OPEN copies).
Writes (exclusive create) under A/controls/:
  results_cs_r10.tsv, results_ci_r10.tsv  one row per run, the columns of the r7 tables;
  k18_table_r10.txt                       every K18 case per mode: kind, EVIDENCE, base and candidate outcome and class
                                          (or place of acceptance), expectation, met, seconds;
  cross_mode_r10.txt                      per mode: cases and runs per group and kind, base against candidate by
                                          outcome with case ids, refusal classes, the sources of the archive refusals,
                                          the SIMULATED and TRACED cases; then the cases whose outcome differs between
                                          the modes, per version;
  compare_r7cand_r10.txt                  per mode, every r7 case: r7's candidate (v2) against r10's candidate (v4)
                                          and against r10's base (v2): outcome and class or place, case by case, every
                                          difference listed; the refusal texts of base and candidate in r10 compared
                                          (the same program as r7's candidate against v4, in the same run folder); the
                                          commission's seven reuse items with their case ids and outcomes;
  summary_r10.txt                         one summary per mode, counts per group, ACTUAL / SIMULATED / TRACED apart.
Starts no process."""
import collections
import json
import re

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/nsc'
O = SP + '/nsc_inputs_open'
RUN = 'r10'
ORDER = ['K1', 'K2', 'K3', 'K4', 'K5', 'K6', 'K7', 'K8', 'K9', 'K10', 'K11/K12', 'K13', 'K14', 'K15', 'K16', 'K17',
         'K18', 'X']
KINDS = ('ACTUAL', 'SIMULATED', 'TRACED')


def esc(x):
    return str(x).replace('\\', '\\\\').replace('\t', '\\t').replace('\n', '\\n')


def load(mode):
    return [json.loads(l) for l in open(f'{A}/controls/guard_{mode}_{RUN}/out/results.jsonl', encoding='utf-8')]


def oc(r):
    return (f'R:{r["outcome_detail"]}' if r['outcome'] == 'R' else
            f'A:{r["created_dir"]}' if r['outcome'] == 'A' else f'?:{r["outcome_detail"]}')


def norm(s):
    return re.sub(r'guard_c[si]_r[0-9]+', '<RUN>', s)


def r7_rows(mode):
    lines = open(f'{O}/prior_controls/results_{mode}_r7.tsv', encoding='utf-8').read().split('\n')
    head = lines[0].split('\t')
    rows = [dict(zip(head, l.split('\t'))) for l in lines[1:] if l]
    return rows


def r7_oc(row):
    if row['outcome'] == 'R':
        return 'R:' + row['class']
    if row['outcome'] == 'A':
        return 'A:' + row['created_directory']
    return '?:' + row['class']


COLS = ['seq', 'id', 'group', 'version', 'mode', 'kind', 'evidence_given', 'expectation', 'outcome', 'status', 'class',
        'resolved_destination_seen_by_lake', 'created_directory', 'shim_calls', 'snapshot_equal', 'met', 'mine']
k18, cross, comp, summ = [], [], [], []
by_mode = {}
for mode in ('cs', 'ci'):
    M = mode.upper()
    rs = load(mode)
    by_mode[M] = rs
    with open(f'{A}/controls/results_{mode}_{RUN}.tsv', 'x', encoding='utf-8') as f:
        f.write('\t'.join(COLS) + '\n')
        for r in rs:
            row = [r['seq'], r['id'], r['group'], r['version'], r['mode'], r['kind'], repr(r['evidence']),
                   r['expected'], r['outcome'], r['code'], r['outcome_detail'] if r['outcome'] == 'R' else '-',
                   repr(r['evidence_seen']) if r['evidence_seen'] is not None else '-', r['created_dir'] or '-',
                   ' | '.join(r['shim']) if r['shim'] else '(none)', r['same'], r['met'], r['mine']]
            f.write('\t'.join(esc(x) for x in row) + '\n')
    cases = {}
    for r in rs:
        cases.setdefault(r['id'], {'group': r['group'], 'kind': r['kind'], 'mine': r['mine']})[r['version']] = r
    # --- summary per mode
    summ.append(f'=== {M} {RUN} (base = the placed script v2, candidate v4): {len(rs)} runs, {len(cases)} cases '
                f'({sum(1 for c in cases.values() if c["mine"])} marked mine)')
    tot = collections.Counter()
    for g in ORDER:
        cs = [c for c in cases.values() if c['group'] == g]
        if not cs:
            continue
        met = sum(1 for c in cs if all(c[v]['met'] for v in ('base', 'cand')))
        notmet = sum(1 for c in cs if any(c[v]['met'] is not True for v in ('base', 'cand')))
        parts = []
        for kind in KINDS:
            rr = [r for r in rs if r['group'] == g and r['kind'] == kind]
            if rr:
                parts.append(f'{kind} runs {len(rr)} (met {sum(1 for r in rr if r["met"])})')
                tot[kind + ' runs'] += len(rr)
                tot[kind + ' met'] += sum(1 for r in rr if r['met'])
                tot[kind + ' cases'] += len({r['id'] for r in rr})
        summ.append(f'  {g:8s} cases {len(cs):4d} (mine {sum(1 for c in cs if c["mine"]):3d})  met {met:4d}  not met '
                    f'{notmet}  | ' + '  '.join(parts))
        tot['cases'] += len(cs)
        tot['met'] += met
        tot['not met'] += notmet
    summ.append(f'  total    cases {tot["cases"]} met {tot["met"]} not met {tot["not met"]} | ' +
                '  '.join(f'{k} cases {tot[k + " cases"]}, runs {tot[k + " runs"]} (met {tot[k + " met"]})'
                          for k in KINDS))
    # --- cross mode, per mode
    cross.append(f'=== {M} {RUN}: {len(rs)} runs, {len(cases)} cases')
    cats = {}
    for cid, c in cases.items():
        b, t = c['base'], c['cand']
        key = f'base {b["outcome"]} / v4 {t["outcome"]}'
        if b['outcome'] == t['outcome'] == 'R':
            key += (' (same class' + (', identical standard error)' if b['stderr'] == t['stderr'] else
                                       ', different standard error)') if b['outcome_detail'] == t['outcome_detail']
                    else ' (different class)')
        cats.setdefault(key, {}).setdefault(c['group'], []).append(cid)
    cross.append(f'--- {M} {RUN}: base against v4, by outcome (case ids per group)')
    for key in sorted(cats):
        total = sum(len(v) for v in cats[key].values())
        cross.append(f'  {key}: {total} cases -- ' + ', '.join(
            f'{g} {len(v)}' for g, v in sorted(cats[key].items(), key=lambda x: ORDER.index(x[0]))))
        for g, ids in sorted(cats[key].items(), key=lambda x: ORDER.index(x[0])):
            cross.append(f'      {g}: ' + (f'{len(ids)} cases ({", ".join(ids[:6])}, ...)' if g == 'K5' and len(ids) > 12
                                           else ', '.join(ids)))
    classes = {}
    for r in rs:
        if r['outcome'] == 'R':
            classes.setdefault(r['version'], collections.Counter())[r['outcome_detail']] += 1
    cross.append(f'--- {M} {RUN}: refusal classes (runs)')
    for v in ('base', 'cand'):
        cross.append(f'  {"v4" if v == "cand" else "base"}: ' + ', '.join(f'{k} {n}' for k, n in sorted(classes[v].items())))
    for v in ('base', 'cand'):
        arc = [r for r in rs if r['version'] == v and r['outcome'] == 'R' and r['outcome_detail'] == 'archive']
        by_id = [r['id'] for r in arc if 'the directory of the archive' in r['stderr']]
        by_name = [r['id'] for r in arc if 'whose name ends in _evidence, ignoring case (an evidence archive)' in r['stderr']]
        cross.append(f'--- {M} {RUN}: {"v4" if v == "cand" else "base"} archive refusals {len(arc)}: by the archive '
                     f'identity {len(by_id)}, by the _evidence name {len(by_name)}' +
                     (f' {by_name}' if len(by_name) <= 12 else f' ({len(by_name)} cases)'))
    for kind in ('SIMULATED', 'TRACED'):
        ids = sorted(cid for cid, c in cases.items() if c['kind'] == kind)
        cross.append(f'--- {M} {RUN}: {kind} cases ({len(ids)}): ' + ', '.join(ids))
    # --- K18 table
    k18.append(f'=== {M}: K18 -- base (the placed script, v2) | candidate v4 (expected, met) | seconds base/v4')
    for cid in [r['id'] for r in rs if r['version'] == 'cand' and r['group'] == 'K18']:
        b, y = cases[cid]['base'], cases[cid]['cand']
        k18.append(f'  {cid} [{y["kind"]}{", mine" if y["mine"] else ""}]: EVIDENCE {norm(repr(y["evidence"]))} | base '
                   f'{oc(b)} (expected {b["expected"]}, met {b["met"]}) | v4 {oc(y)} (expected {y["expected"]}, met '
                   f'{y["met"]}) | {b["seconds"]}/{y["seconds"]} s' +
                   (f' | trace v4 {json.dumps(y["trace"], sort_keys=True)}' if y['kind'] == 'TRACED' else ''))
    # --- comparison with r7's candidate
    r7 = r7_rows(mode)
    r7c = {row['id']: row for row in r7 if row['version'] == 'cand'}
    v4 = {r['id']: r for r in rs if r['version'] == 'cand'}
    b2 = {r['id']: r for r in rs if r['version'] == 'base'}
    diff_c = [cid for cid in r7c if cid in v4 and r7_oc(r7c[cid]) != oc(v4[cid])]
    diff_b = [cid for cid in r7c if cid in b2 and r7_oc(r7c[cid]) != oc(b2[cid])]
    missing = [cid for cid in r7c if cid not in v4]
    comp.append(f'=== {M}: r7 candidate (v2) against r10: {len(r7c)} r7 cases; {sum(1 for c in r7c if c in v4)} of them '
                f'in r10; missing from r10: {missing}')
    comp.append(f'  r10 candidate (v4) differs from r7\'s candidate in outcome, class or place: {len(diff_c)} cases')
    for cid in diff_c:
        comp.append(f'    {cid}: r7 candidate {r7_oc(r7c[cid])} -> v4 {oc(v4[cid])} (expected {v4[cid]["expected"]}, '
                    f'met {v4[cid]["met"]})')
    comp.append(f'  r10 base (the placed script, v2) differs from r7\'s candidate in outcome, class or place: '
                f'{len(diff_b)} cases {diff_b}')
    new = sorted(c for c in v4 if c not in r7c)
    comp.append(f'  cases new in r10 ({len(new)}): ' + ', '.join(new))
    same_text, other_text = [], {}
    for cid, c in cases.items():
        b, t = c['base'], c['cand']
        if b['outcome'] == t['outcome'] == 'R' and b['outcome_detail'] == t['outcome_detail']:
            if b['stderr'] == t['stderr']:
                same_text.append(cid)
            else:
                other_text.setdefault(t['outcome_detail'], []).append(cid)
    comp.append(f'  r10, both versions refuse with the same class: the standard error identical in {len(same_text)} '
                f'cases, different in {sum(len(v) for v in other_text.values())}:')
    for k, ids in sorted(other_text.items()):
        comp.append(f'    {k} ({len(ids)}): ' + ', '.join(ids))
        for cid in ids[:40]:
            comp.append(f'      {cid}:')
            comp.append(f'        base: {norm(cases[cid]["base"]["stderr"].splitlines()[0])[:400]}')
            comp.append(f'        v4:   {norm(cases[cid]["cand"]["stderr"].splitlines()[0])[:400]}')
    reuse = [('the ordinary nested archive', lambda i: i.startswith('K17.N1.')),
             ('the marked target', lambda i: i.startswith('K17.N3.')),
             ('top-level archive aliases (names of docs/ that are links, their targets and second links)',
              lambda i: re.match(r'K17\.(R|E|U)[1-5]\.|K17\.A[12]\.|X1\.|X2\.', i) is not None),
             ('frozen-M6-shaped archives', lambda i: i.startswith('K2.') or (i.startswith('K6.') and 'm6' in
                                                                          v4[i]['evidence'] and 'collision' not in v4[i]['evidence'])),
             ('F2/F3 archives', lambda i: i.startswith(('K1.', 'K3.', 'K6.link-to-F2F3'))),
             ('case-sensitive siblings', lambda i: i.startswith(('K8.distinct-sibling', 'K8.fresh-sibling'))),
             ('unknown case mode (the candidate refuses unknown-mode)',
              lambda i: v4[i]['outcome'] == 'R' and v4[i]['outcome_detail'] == 'unknown-mode')]
    comp.append(f'--- {M}: the commission\'s seven reuse items (r7 cases rerun in r10): case ids, base -> v4')
    for title, pick in reuse:
        ids = [cid for cid in v4 if cid in r7c and pick(cid)]
        comp.append(f'  {title}: {len(ids)} cases, met (both versions) '
                    f'{sum(1 for cid in ids if v4[cid]["met"] and b2[cid]["met"])}')
        for cid in ids:
            comp.append(f'      {cid}: base {oc(b2[cid])} -> v4 {oc(v4[cid])}')
# --- cross-mode differences
cross.append('=== cases whose outcome differs between CS and CI (case ids in both runs)')
for v in ('base', 'cand'):
    cs_, ci_ = ({r['id']: r for r in by_mode[m] if r['version'] == v} for m in ('CS', 'CI'))
    both = [cid for cid in cs_ if cid in ci_]
    d = [cid for cid in both if oc(cs_[cid]) != oc(ci_[cid])]
    only_cs = sorted(c for c in cs_ if c not in ci_)
    only_ci = sorted(c for c in ci_ if c not in cs_)
    cross.append(f'  {"v4" if v == "cand" else "base"}: {len(d)} of {len(both)} cases differ; only on CS: {only_cs}; '
                 f'only on CI: {only_ci}')
    for cid in d:
        cross.append(f'    {cid}: CS {oc(cs_[cid])} | CI {oc(ci_[cid])}')
for name, lines in ((f'k18_table_{RUN}.txt', k18), (f'cross_mode_{RUN}.txt', cross),
                    (f'compare_r7cand_{RUN}.txt', comp), (f'summary_{RUN}.txt', summ)):
    with open(f'{A}/controls/{name}', 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines) + '\n')
print('\n'.join(summ))
print('\n'.join(l for l in comp if l.startswith(('===', '  r10', '    K', '  cases new')) and len(l) < 400)[:6000])
