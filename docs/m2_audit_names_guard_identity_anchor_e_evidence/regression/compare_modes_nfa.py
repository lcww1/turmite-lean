"""compare_modes_nfa.py -- the companion comparison of step 4: reads the results files of the guard controls in the two
modes and writes, for each mode, every case (and lifecycle step) whose outcome or standard error differs between the
baseline and the script under test; checks that both modes ran the same cases (ids, versions, EVIDENCE values, the
replica path normalised); and tabulates the letter-case cases with their outcomes per mode and version.

Usage: python3 -I compare_modes_nfa.py CI_RESULTS_JSON CS_RESULTS_JSON OUT_TXT   (OUT_TXT is opened with mode 'x')
"""
import json, os, sys

ci_path, cs_path, out_path = sys.argv[1:4]
OUT = open(out_path, 'x', encoding='utf-8')


def say(line=''):
    OUT.write(line + '\n')
    print(line)


def load(path):
    data = json.load(open(path, encoding='utf-8'))
    runs = data['runs']
    for r in runs:
        rep = os.path.join(os.path.dirname(os.path.dirname(r['shim_log'])), 'replica')
        r['stderr_n'] = r['stderr'].replace(rep, '@REP@')
        r['evidence_n'] = r['evidence'].replace(rep, '@REP@') if r['evidence'] else r['evidence']
    return data, runs


ci, ci_runs = load(ci_path)
cs, cs_runs = load(cs_path)
say(f'compare_modes_nfa.py: CI results {ci_path} (observed fold={ci["fold"]}), CS results {cs_path} (observed fold={cs["fold"]})')
key = lambda r: (r['case'], r['version'], r['evidence_n'])
ci_keys, cs_keys = [key(r) for r in ci_runs], [key(r) for r in cs_runs]
say(f'runs: CI {len(ci_runs)}, CS {len(cs_runs)}; the same cases, versions and EVIDENCE values in the same order in both '
    f'modes: {"yes" if ci_keys == cs_keys else "NO"}')
for label, runs in (('CI', ci_runs), ('CS', cs_runs)):
    met = sum(1 for r in runs if r['met'])
    say(f'{label}: runs {len(runs)}, per-run expectations met {met}, not met {len(runs) - met}')

for label, runs in (('CI', ci_runs), ('CS', cs_runs)):
    pairs = {}
    for r in runs:
        pairs.setdefault(r['case'], {})[r['version']] = r
    differing = []
    for case, v in pairs.items():
        b, t = v['baseline'], v['repaired']
        if b['observed'] != t['observed'] or b['stderr_n'] != t['stderr_n']:
            differing.append((case, b, t))
    say('')
    say(f'=== {label}: cases whose outcome or standard error differs between the baseline and the script under test '
        f'({len(differing)} of {len(pairs)}) ===')
    for case, b, t in differing:
        say(f'{case}  EVIDENCE={b["evidence_n"]!r}: baseline {b["observed"]} (exit {b["code"]}), repaired {t["observed"]} '
            f'(exit {t["code"]}); standard error {"identical" if b["stderr_n"] == t["stderr_n"] else "differs"}')
        say(f'    baseline: {b["stderr_n"].splitlines()[0] if b["stderr_n"] else "(empty)"}')
        say(f'    repaired: {t["stderr_n"].splitlines()[0] if t["stderr_n"] else "(empty)"}')
    same = [c for c, v in pairs.items() if v['baseline']['observed'] == v['repaired']['observed']
            and v['baseline']['stderr_n'] == v['repaired']['stderr_n']]
    say(f'{label}: {len(same)} cases with the same outcome AND the same standard error in both versions')

say('')
say('=== letter-case and identity cases: expected / observed, baseline -> repaired, per mode ===')
wanted = [c for c in dict.fromkeys(r['case'] for r in ci_runs)
          if c.split('-')[0] in ('a', 'b', 'c', 'd', 'd2', 'e') or c.startswith(('e-life', 'g07', 'g14', 'g15', 'g16', 'f-upper'))]
idx = {(lab, r['case'], r['version']): r for lab, runs in (('CI', ci_runs), ('CS', cs_runs)) for r in runs}
say(f'{"case":16s} {"EVIDENCE":52s} {"CI exp":7s} {"CI obs":7s} {"CS exp":7s} {"CS obs":7s}')
for c in wanted:
    b = idx[('CI', c, 'baseline')]
    cell = lambda lab, f: f'{idx[(lab, c, "baseline")][f]}->{idx[(lab, c, "repaired")][f]}'
    say(f'{c:16s} {b["evidence_n"]!s:52s} {cell("CI", "expected"):7s} {cell("CI", "observed"):7s} '
        f'{cell("CS", "expected"):7s} {cell("CS", "observed"):7s}')
OUT.close()
