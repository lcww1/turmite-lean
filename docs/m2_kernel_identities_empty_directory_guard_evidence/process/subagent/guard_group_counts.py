"""guard_group_counts.py -- Phase 3 (kie), for the report's second version (the session's finding S-4): what the
E-populated runs of the final guard controls exercise, counted from the results files of record. Reads
A/guard_cs_r2/out/guard_results.json and A/guard_ci_r2/out/guard_results.json; writes OUT (mode 'x') and prints it.
For every group of the populated state, per mode: the cases, the runs (parent and repaired), how many met, the
observed outcomes, and the refusal reasons found in the runs' standard error, classed by fixed phrases of the
verifier's own messages (R1/R2/R3 as the guard names them, "already exists", the historical-archive refusal, and the
rest by its first words with the replica path removed). For the groups that hold the existing destinations, the
links and the confinement cases, every case with its evidence path and reason class.
Usage: python3 -I guard_group_counts.py OUT.txt      ASCII. Reads only."""
import collections, json, os, re, sys

A = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
OUT = open(sys.argv[1], 'x', encoding='utf-8')


def say(s=''):
    OUT.write(s + '\n')
    print(s)


def reason(r):
    err = (r.get('stderr') or '').splitlines()
    if r['observed'] != 'R':
        return 'accepted' if r['observed'] == 'A' else 'other'
    first = err[0] if err else ''
    tags = re.findall(r'\(R[123]\b', first) + re.findall(r'\bR[123] \(', first)
    classes = []
    if 'already exists' in first:
        classes.append('already exists')
    if 'a historical evidence archive' in first:
        classes.append('historical archive name')
    for t in ('R1', 'R2', 'R3'):
        if re.search(r'\b' + t + r' \(', first):
            classes.append(t)
    if 'name the same entry of docs/' in first:
        classes.append('name equivalence')
    if not classes:
        text = re.sub(r"/private/tmp/\S+?/replica", '<REP>', first)
        classes.append('other: ' + text[len('verify_parity: refused: '):][:110])
    return ' + '.join(classes)


DETAIL = ('g01 [j]', 'g02', 'g06', 'g09', 'g10', 'g11 [j]', 'f')
say('guard_group_counts.py -- the E-populated runs of the final guard controls, by group (results of record)')
for mode in ('cs', 'ci'):
    path = os.path.join(A, f'guard_{mode}_r2', 'out', 'guard_results.json')
    d = json.load(open(path, encoding='utf-8'))
    runs = [r for r in d['runs'] if r.get('state') == 'populated']
    say('')
    say(f'== mode {d.get("mode")} ({path}): populated runs {len(runs)}, met {sum(1 for r in runs if r["met"])}')
    groups = collections.OrderedDict()
    for r in runs:
        g = groups.setdefault(r['group'], dict(cases=collections.OrderedDict(), runs=0, met=0,
                                               out=collections.Counter(), why=collections.Counter()))
        g['cases'].setdefault(r['case'], []).append(r)
        g['runs'] += 1
        g['met'] += 1 if r['met'] else 0
        g['out'][r['observed']] += 1
        g['why'][reason(r)] += 1
    total_cases = 0
    for name, g in groups.items():
        total_cases += len(g['cases'])
        say(f'  {name:14s} cases {len(g["cases"]):3d}  runs {g["runs"]:3d}  met {g["met"]:3d}  observed '
            f'{dict(sorted(g["out"].items()))}  reasons {dict(sorted(g["why"].items()))}')
    say(f'  cases in all: {total_cases}')
    for name in DETAIL:
        if name not in groups:
            continue
        say(f'  -- {name}: every case (evidence; observed parent/repaired; reason of the repaired run)')
        for cid, rs in groups[name]['cases'].items():
            by = {r['version']: r for r in rs}
            rep = by.get('repaired') or rs[-1]
            say(f'     {cid:24s} {str(rep.get("evidence"))[:70]:70s} {by.get("parent", {}).get("observed")}/'
                f'{rep["observed"]}  {reason(rep)}')
OUT.close()
