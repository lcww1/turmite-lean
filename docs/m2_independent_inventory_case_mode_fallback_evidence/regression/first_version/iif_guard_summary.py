"""iif_guard_summary.py -- the summary of iif_guard.py's two invocations (adapted from a copy of
docs/m2_kernel_identities_empty_directory_guard_evidence/regression/kie_guard_summary_r2.py). Reads D/guard_cs_<rN>/out
and D/guard_ci_<rN>/out and writes D/guard_summary_<tag>.txt (mode 'x'): per mode the file-system personality as
diskutil printed it, the independent mode checks, the totals per group, the groups that must agree between the parent
and the repaired script (and whether they did), the TABLE of the SIMULATED group F-faults (scenario x destination x
mode: expected and observed per version, the kind of refusal text, the injected faults seen in the trace), and every
case whose outcome or standard error differs between the versions. Reads only under D. ASCII.
Usage: python3 -I iif_guard_summary.py rN TAG [D]      (D: default the folder of this script)"""
import json, os, sys

RUN, TAG = sys.argv[1], sys.argv[2]
A = os.path.realpath(sys.argv[3]) if len(sys.argv) > 3 else os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
OUT = open(os.path.join(A, f'guard_summary_{TAG}.txt'), 'x', encoding='utf-8')
UNKNOWN = 'the case mode of docs/ could not be established'


def say(line=''):
    OUT.write(line + '\n')
    print(line)


data = {}
say(f'guard_summary_{TAG}.txt -- from {A}/guard_cs_{RUN}/out and {A}/guard_ci_{RUN}/out (iif_guard.py, run {RUN})')
for mode in ('CS', 'CI'):
    out = os.path.join(A, f'guard_{mode.lower()}_{RUN}', 'out')
    data[mode] = json.load(open(os.path.join(out, 'guard_results.json'), encoding='utf-8'))
    di = open(os.path.join(out, 'diskutil_info.txt'), encoding='utf-8').read().splitlines()
    pers = [l.strip() for l in di if 'Personality' in l]
    runs = data[mode]['runs']
    say('')
    say(f'=== mode {mode}: {out}')
    say(f'  diskutil info: {pers}')
    say(f'  independent mode check before each of the {len(runs)} runs: {sorted({r["mode_before"] for r in runs})}')
    say(f'  per-run expectations met {sum(1 for r in runs if r["met"])}, not met {sum(1 for r in runs if not r["met"])}')
    for g, t in sorted(data[mode]['totals'].items()):
        say(f'  {g:34s} cases {t["cases"]:4d}  met {t["met"]:4d}  not met {t["not met"]:4d}')
    agree = [r for r in runs if r['group'] != 'F-faults (SIMULATED)']
    say(f'  groups that must agree between the versions (everything but F-faults): {len(agree)} runs; differing cases '
        f'among them: {sum(1 for s, d in data[mode]["diffs"] if not d.startswith("F-faults"))}')
say('')
say('=== F-faults (SIMULATED; os.pathconf made to raise, and the named lstat/listdir fault injected; the guard program')
say('    unchanged). Per mode and version: expected -> observed; refusal text: unknown = "could not be established",')
say('    known = the name-equivalence text without it, archive = "a historical evidence archive"; INJECTED: the faults')
say('    the trace shows were raised (path: call numbers).')
by = {}
for mode in ('CS', 'CI'):
    for r in data[mode]['runs']:
        if r['group'] == 'F-faults (SIMULATED)':
            by.setdefault(r['case'], {})[(mode, r['version'])] = r


def kind(r):
    if r['observed'] != 'R':
        return ''
    s = r['stderr1']
    return 'unknown' if UNKNOWN in s else ('archive' if 'a historical evidence archive' in s else 'known')


def injected(r):
    seen = {}
    for l in r.get('sim_lines') or []:
        if ' INJECTED ' in l:
            what = l.split(': INJECTED ')[0].replace('SIMULATED ', '')
            if ' call ' in what:
                p, c = what.rsplit(' call ', 1)
                seen.setdefault(p, []).append(c)
            else:
                seen.setdefault(what, [])
    return '; '.join(f'{p}: {",".join(c) if c else "-"}' for p, c in seen.items()) or 'none'


say(f'{"case":20s} {"mode":4s} {"parent exp->obs (text)":28s} {"repaired exp->obs (text)":28s} met  injected (parent | repaired)')
for case, cells in by.items():
    for mode in ('CS', 'CI'):
        p, q = cells.get((mode, 'parent')), cells.get((mode, 'repaired'))
        if not p or not q:
            continue
        pc = f'{p["expected"]}->{p["observed"]} ({kind(p)})'
        qc = f'{q["expected"]}->{q["observed"]} ({kind(q)})'
        say(f'{case:20s} {mode:4s} {pc:28s} {qc:28s} {"yes" if p["met"] and q["met"] else "NO ":4s} '
            f'{injected(p)} | {injected(q)}')
say('')
say('=== the scenarios (as the cases name them)')
seen = set()
for mode in ('CS',):
    for r in data[mode]['runs']:
        if r['group'] == 'F-faults (SIMULATED)' and r['case'].split('-')[0] not in seen:
            seen.add(r['case'].split('-')[0])
            say(f'  {r["case"].split("-")[0]}: SIMULATED spec {json.dumps(r["sim"], sort_keys=True)}')
say('')
for mode in ('CS', 'CI'):
    say(f'=== {mode}: every case whose outcome or standard error differs between parent and repaired '
        f'({len(data[mode]["diffs"])})')
    for s, d in data[mode]['diffs']:
        say(f'  [{s}] ' + d.splitlines()[0])
OUT.close()
