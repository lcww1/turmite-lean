"""compare_r1_r2.py -- Phase 2: every guard case whose OUTCOME, refusal CLASS or STANDARD ERROR differs between Phase 1
(run r1: the parent and v1) and Phase 2 (run r2: the parent and v2), per mode, from A/guard_<cs|ci>_r1/out/
guard_results.json and A/guard_<cs|ci>_r2/out/guard_results.json. Two comparisons per mode: v1 against v2 (the
repaired column of each run) and the parent of r1 against the parent of r2. Standard error is compared after
normalising the run folder in it (guard_<mode>_r1 and guard_<mode>_r2 both become guard_<mode>_rN). The class: r2's
results carry it; for r1 the same classifier (a copy of iif_guard_r2.py's refusal_class) is applied to the first line
of standard error of every refused run (exit 2). A case present in one run only is listed as such.
Reads only under A; writes A/compare_r1_r2.txt (mode 'x'). ASCII. Usage: python3 -I compare_r1_r2.py"""
import json, os, re

A = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
OUT = open(os.path.join(A, 'compare_r1_r2.txt'), 'x', encoding='utf-8')


def say(line=''):
    OUT.write(line + chr(10))
    print(line)


def refusal_class(first_line):
    if 'a historical evidence archive' in first_line:
        return 'archive'
    if 'the case mode of docs/ could not be established' in first_line:
        return 'UNKNOWN'
    if re.search(r'the lookup of docs/[^ ]+ failed \([A-Z0-9]+\), so the file system did not say whether the two name '
                 r'the same entry', first_line):
        return 'LOOKUP'
    if 'which would name the same entry of docs/ as the reserved archive name' in first_line:
        return 'KNOWN'
    if 'already exists (file, directory or symlink)' in first_line:
        return 'exists'
    if 'beneath the existing evidence archive' in first_line:
        return 'beneath'
    if 'outside the authorised docs/ directory' in first_line:
        return 'outside'
    if 'EVIDENCE is not set or empty' in first_line:
        return 'unset'
    return 'other'


say('compare_r1_r2.txt -- Phase 1 (r1: parent, v1) against Phase 2 (r2: parent, v2), from ' + A)
total_diff = {}
for mode in ('CS', 'CI'):
    runs = {}
    for run in ('r1', 'r2'):
        p = os.path.join(A, f'guard_{mode.lower()}_{run}', 'out', 'guard_results.json')
        data = json.load(open(p, encoding='utf-8'))
        rows = {}
        for r in data['runs']:
            key = (r['case'], r['version'])
            assert key not in rows, key
            cls = r.get('cls') if 'cls' in r else (refusal_class(r['stderr1']) if r['code'] == 2 else '')
            err = r['stderr'].replace(f'guard_{mode.lower()}_{run}', f'guard_{mode.lower()}_rN')
            rows[key] = dict(group=r['group'], observed=r['observed'], code=r['code'], cls=cls, stderr=err)
        runs[run] = rows
        say(f'  {mode} {run}: {len(rows)} runs from {p}')
    for title, v1, v2 in (('v1 (r1 repaired) -> v2 (r2 repaired)', 'repaired', 'repaired'),
                          ('parent (r1) -> parent (r2)', 'parent', 'parent')):
        a = {k[0]: v for k, v in runs['r1'].items() if k[1] == v1}
        b = {k[0]: v for k, v in runs['r2'].items() if k[1] == v2}
        diff = [c for c in a if c in b and (a[c]['observed'], a[c]['cls'], a[c]['stderr']) != (b[c]['observed'], b[c]['cls'], b[c]['stderr'])]
        only_a = [c for c in a if c not in b]
        only_b = [c for c in b if c not in a]
        total_diff[(mode, title)] = (diff, only_a, only_b)
        say('')
        say(f'=== {mode}: {title}: {len(a)} and {len(b)} cases; in both {len(set(a) & set(b))}; differing {len(diff)}; '
            f'only in r1 {len(only_a)}; only in r2 (new) {len(only_b)}')
        for c in diff:
            x, y = a[c], b[c]
            say(f'  DIFFERS {c} [{x["group"]}]: outcome {x["observed"]} (exit {x["code"]}) -> {y["observed"]} (exit '
                f'{y["code"]}); class {x["cls"] or "-"} -> {y["cls"] or "-"}; standard error '
                f'{"identical" if x["stderr"] == y["stderr"] else "DIFFERS"}')
            if x['stderr'] != y['stderr']:
                for l in x['stderr'].splitlines():
                    say('      r1 | ' + l)
                for l in y['stderr'].splitlines():
                    say('      r2 | ' + l)
        for c in only_a:
            say(f'  ONLY IN r1 {c} [{a[c]["group"]}]')
        for c in only_b:
            y = b[c]
            say(f'  NEW IN r2 {c} [{y["group"]}]: {y["observed"]} (exit {y["code"]}), class {y["cls"] or "-"}')
say('')
say('=== totals')
for (mode, title), (diff, only_a, only_b) in total_diff.items():
    say(f'  {mode} {title}: differing {diff}; only in r1 {only_a}; new in r2 {only_b}')
OUT.close()
