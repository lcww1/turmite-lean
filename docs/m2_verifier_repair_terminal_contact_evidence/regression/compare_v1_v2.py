"""compare_v1_v2.py -- companion of guard_controls.py (Phase 2): from the RECORDED results of two guard runs, show that
for every case of the first run's matrix the outcome and the complete standard error of the script under test of the
second run equal those of the first run's script under test, the cases named in --except excepted. The two runs' baseline
columns are compared the same way (they must agree too, since the baseline script is the same).

Usage: python3 -I compare_v1_v2.py RESULTS_RUN1.json RESULTS_RUN2.json OUT_LOG [--except ID ...]
RESULTS_RUN*.json are the guard_controls_results.json files of the two runs. OUT_LOG must not exist yet.
Compared per (case id, version): exit status; standard error, complete, with each run's own replica path replaced by
<REP>; shim-log length; snapshot equality; the entries created and those vanished. Each run's replica path is the
'replica' directory beside that run's shimlogs/ (taken from the recorded shim-log paths).
Exit status 0 iff every compared pair is equal and every case of run 1 (exceptions aside) is present in run 2.
"""
import argparse, json, os, sys

ap = argparse.ArgumentParser()
ap.add_argument('run1')
ap.add_argument('run2')
ap.add_argument('out_log')
ap.add_argument('--except', dest='excepted', nargs='*', default=[])
args = ap.parse_args()
LOG = []


def say(s=''):
    LOG.append(s)
    print(s, flush=True)


def load(path):
    rows = json.load(open(path))
    reps = {os.path.join(os.path.dirname(os.path.dirname(r['shim_log'])), 'replica') for r in rows}
    assert len(reps) == 1, reps
    rep = reps.pop()
    out = {}
    for r in rows:
        key = (r['case'], r['version'])
        assert key not in out, key
        norm = lambda s: s.replace(rep, '<REP>') if isinstance(s, str) else s
        out[key] = dict(code=r['code'], stderr=norm(r['stderr']), shim_len=r['shim_len'], same=r['same'],
                        created=r['created'], vanished=r['vanished'], evidence=norm(r['evidence']))
    return rep, out


rep1, R1 = load(args.run1)
rep2, R2 = load(args.run2)
say(f'compare_v1_v2.py: run 1 {args.run1} (replica {rep1}); run 2 {args.run2} (replica {rep2})')
say(f'excepted case ids: {args.excepted}')
keys = sorted(k for k in R1 if k[0] not in args.excepted)
missing = [k for k in keys if k not in R2]
fields = ('code', 'stderr', 'shim_len', 'same', 'created', 'vanished', 'evidence')
equal = {'baseline': 0, 'repaired': 0}
differ = []
for k in keys:
    if k not in R2:
        continue
    diffs = [f for f in fields if R1[k][f] != R2[k][f]]
    if diffs:
        differ.append((k, diffs))
    else:
        equal[k[1]] += 1
new_in_2 = sorted({k[0] for k in R2} - {k[0] for k in R1})
skipped = sorted({k[0] for k in R1 if k[0] in args.excepted})
for k, diffs in differ:
    say(f'DIFFERENT {k}: {diffs}')
    for f in diffs:
        say(f'    run 1 {f}: {R1[k][f]!r}')
        say(f'    run 2 {f}: {R2[k][f]!r}')
for k in missing:
    say(f'MISSING in run 2: {k}')
say(f'pairs compared: {len(keys) - len(missing)} ({sum(1 for k in keys if k[1] == "repaired")} script-under-test runs, '
    f'{sum(1 for k in keys if k[1] == "baseline")} baseline runs)')
say(f'equal: script under test {equal["repaired"]}, baseline {equal["baseline"]}; different: {len(differ)}; '
    f'missing in run 2: {len(missing)}')
say(f'case ids of run 1 excepted: {skipped}; case ids new in run 2: {new_in_2}')
ok = not differ and not missing
say('RESULT: ' + ('IDENTICAL OUTCOMES AND STANDARD ERROR FOR EVERY COMPARED CASE' if ok else 'DIFFERENCES FOUND'))
with open(args.out_log, 'x') as f:
    f.write('\n'.join(LOG) + '\n')
sys.exit(0 if ok else 1)
