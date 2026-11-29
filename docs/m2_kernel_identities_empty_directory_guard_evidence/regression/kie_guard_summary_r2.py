"""kie_guard_summary_r2.py -- the FINAL form (Phase 2) of kie_guard_summary.py. Reads the results of kie_guard_r2.py in
both modes (D/guard_cs_<rN>/out, D/guard_ci_<rN>/out) and writes D/guard_summary_<rN>.txt (mode 'x'): per mode the
file-system personality as diskutil printed it, the independent mode checks, the commission's table for E-empty and
E-digit (parent -> repaired, expected and observed), the lifecycles, the preserved handling, the E-populated totals and
differences, the SIMULATED E-fallback rows and the lettered control. Reads only under D. ASCII.
Usage: python3 -I kie_guard_summary_r2.py rN [D]      (D: default the folder of this script)"""
import json, os, sys

A = os.path.realpath(sys.argv[2]) if len(sys.argv) > 2 else os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
RUN = sys.argv[1]
OUT = open(os.path.join(A, f'guard_summary_{RUN}.txt'), 'x', encoding='utf-8')


def say(line=''):
    OUT.write(line + '\n')
    print(line)


data = {}
for mode in ('CS', 'CI'):
    out = os.path.join(A, f'guard_{mode.lower()}_{RUN}', 'out')
    data[mode] = json.load(open(os.path.join(out, 'guard_results.json'), encoding='utf-8'))
    di = open(os.path.join(out, 'diskutil_info.txt'), encoding='utf-8').read().splitlines()
    pers = [l.strip() for l in di if 'Personality' in l]
    runs = data[mode]['runs']
    say(f'=== mode {mode}: {out}')
    say(f'  diskutil info: {pers}')
    say(f'  independent mode check before each of the {len(runs)} runs: {sorted({r["mode_before"] for r in runs})}')
    say(f'  docs/ listings recorded before each run: E-empty {sorted({tuple(r["docs_before"]) for r in runs if r["state"] == "empty"})}; '
        f'E-digit {sorted({tuple(r["docs_before"]) for r in runs if r["state"] == "digit"} )}'[:400])
    say(f'  per-run expectations met {sum(1 for r in runs if r["met"])}, not met {sum(1 for r in runs if not r["met"])}')
    pop = [r for r in runs if r['state'] == 'populated']
    say(f'  E-populated: {len(pop)} runs, met {sum(1 for r in pop if r["met"])}; differences parent/repaired: '
        f'{sum(1 for s, d in data[mode]["diffs"] if s == "populated")}')
    sim = [r for r in runs if r['sim']]
    say(f'  E-fallback (SIMULATED): {len(sim)} runs, met {sum(1 for r in sim if r["met"])}; every SIMULATED shim log holds '
        f'one line: {all(len(r["sim_lines"]) == 1 for r in sim)}')

rows = {}
for mode in ('CS', 'CI'):
    for r in data[mode]['runs']:
        rows[(mode, r['case'], r['version'], r['seq'])] = r
say('')
say('=== the commission\'s table: E-empty and E-digit (parent -> repaired; R refused, A accepted), both modes')
say(f'{"case":28s} {"EVIDENCE":44s} {"CS exp":8s} {"CS obs":8s} {"CI exp":8s} {"CI obs":8s}')


def cell(mode, case, field):
    vals = {}
    for (m, c, v, s), r in rows.items():
        if m == mode and c == case:
            vals[v] = r[field]
    return f'{vals.get("parent", "-")}->{vals.get("repaired", "-")}'


cases = [r['case'] for r in data['CS']['runs'] if r['state'] in ('empty', 'digit') and r['group'] in ('E-empty', 'E-digit')]
for case in dict.fromkeys(cases):
    ev = next(r['evidence'] for r in data['CS']['runs'] if r['case'] == case)
    say(f'{case:28s} {ev!s:44s} {cell("CS", case, "expected"):8s} {cell("CS", case, "observed"):8s} '
        f'{cell("CI", case, "expected"):8s} {cell("CI", case, "observed"):8s}')
say('')
say('=== lifecycles from the empty and digit-only docs/ (per mode, per version: observed per step)')
for mode in ('CS', 'CI'):
    seqs = {}
    for r in data[mode]['runs']:
        if '-life-' in r['group']:
            seqs.setdefault((r['group'], r['version']), []).append(f'{r["evidence"]}:{r["observed"]}(exp {r["expected"]})')
    for (g, v), steps in sorted(seqs.items()):
        say(f'  {mode} {g:22s} {v:8s} ' + ' | '.join(steps))
say('')
say('=== preserved handling (both modes): case, observed parent/repaired, standard error identical')
for mode in ('CS', 'CI'):
    pr = [r for r in data[mode]['runs'] if r['group'] == 'preserved']
    by = {}
    for r in pr:
        by.setdefault(r['case'], {})[r['version']] = r
    same = sum(1 for c, v in by.items() if v['parent']['stderr'] == v['repaired']['stderr'] and v['parent']['observed'] == v['repaired']['observed'])
    say(f'  {mode}: {len(by)} cases; identical outcome and standard error in both versions: {same}; '
        + '; '.join(f'{c} {v["parent"]["observed"]}/{v["repaired"]["observed"]}' for c, v in by.items()))
say('')
say('=== E-fallback (SIMULATED; the repaired entry point only; python3 shim first on PATH)')
for mode in ('CS', 'CI'):
    for r in data[mode]['runs']:
        if r['sim']:
            unknown = 'the case mode of docs/ could not be established' in r['stderr']
            say(f'  {mode} SIMULATED {r["sim"]:8s} {r["state"]:9s} {r["evidence"]!s:40s} exp {r["expected"]} obs '
                f'{r["observed"]} met {r["met"]} "could not be established" in stderr: {unknown}')
say('')
say('=== the lettered state with the real capability (no shim), both versions')
for mode in ('CS', 'CI'):
    for r in data[mode]['runs']:
        if r['group'] == 'lettered (real)':
            say(f'  {mode} {r["version"]:8s} {r["evidence"]!s:40s} exp {r["expected"]} obs {r["observed"]} met {r["met"]}')
say('')
for mode in ('CS', 'CI'):
    say(f'=== {mode}: every case whose outcome or standard error differs between parent and repaired '
        f'({len(data[mode]["diffs"])})')
    for s, d in data[mode]['diffs']:
        say(f'  [{s}] ' + d.splitlines()[0])
OUT.close()
