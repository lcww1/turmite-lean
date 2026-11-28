"""compare_runs_v1_v2_nfa.py -- Phase 2 step 2: compares the runs of the control suites on the script's version 1
(Phase 1) with those on version 2 (Phase 2), to show what, if anything, differs between them.
Guard controls, per mode: every run (case, version) by its observed outcome, expectation, exit status, complete
standard error, shim-log lines, entries created or vanished and snapshot equality (each run's replica path
normalised to @REP@). Audit controls: the rows of the table of expectations and of the recorded observations of the
two logs, with the work directory normalised to @W@, durations to <t> and the script-under-test file name to
@SCRIPT@.
Usage: python3 -I compare_runs_v1_v2_nfa.py V1_CI_JSON V2_CI_JSON V1_CS_JSON V2_CS_JSON V1_AUDIT_LOG V2_AUDIT_LOG OUT_TXT
(OUT_TXT is opened with mode 'x'; nothing else is written.)
"""
import json, os, re, sys

v1ci, v2ci, v1cs, v2cs, v1a, v2a, out_path = sys.argv[1:8]
OUT = open(out_path, 'x', encoding='utf-8')


def say(line=''):
    OUT.write(line + '\n')
    print(line)


FIELDS = ('observed', 'expected', 'met', 'code', 'stderr', 'shim_lines', 'created', 'vanished', 'same', 'evidence')


def guard(path):
    rows = {}
    for r in json.load(open(path, encoding='utf-8'))['runs']:
        rep = os.path.join(os.path.dirname(os.path.dirname(r['shim_log'])), 'replica')
        n = {k: (r[k].replace(rep, '@REP@') if isinstance(r[k], str) else r[k]) for k in FIELDS}
        key = (r['case'], r['version'])
        assert key not in rows, key
        rows[key] = n
    return rows


say(f'compare_runs_v1_v2_nfa.py')
total_diff = 0
for label, a, b in (('CI', v1ci, v2ci), ('CS', v1cs, v2cs)):
    ra, rb = guard(a), guard(b)
    keys_same = list(ra) == list(rb)
    diff = [(k, f) for k in ra if k in rb for f in FIELDS if ra[k][f] != rb[k][f]]
    total_diff += len(diff) + (0 if keys_same else 1)
    say(f'guard {label}: v1 runs {len(ra)}, v2 runs {len(rb)}; the same (case, version) keys in the same order: '
        f'{"yes" if keys_same else "NO"}; field differences over {len(FIELDS)} fields per run: {len(diff)}')
    for k, f in diff[:20]:
        say(f'    {k} {f}: v1 {ra[k][f]!r} | v2 {rb[k][f]!r}')


def audit(path):
    text = open(path, encoding='utf-8').read()
    w = re.search(r'^workdir (\S+)$', text, re.M).group(1)
    s = re.search(r'^script under test (\S+) sha256', text, re.M).group(1)
    lines = text.split('\n')
    t0 = lines.index('=== table of expectations')
    t1 = next(i for i, l in enumerate(lines) if l.startswith('=== totals'))
    rows = []
    for l in lines[t0 + 1:t1]:
        if l.startswith('=== '):
            continue
        l = l.replace(w, '@W@').replace(s, '@SCRIPT@')
        l = re.sub(r'\b\d+(\.\d+)? s\b', '<t> s', l)
        rows.append(l)
    totals = re.sub(r'\b\d+ s\b', '<t> s', lines[t1])
    return rows, totals


ra, ta = audit(v1a)
rb, tb = audit(v2a)
only_a = [r for r in ra if r not in rb]
only_b = [r for r in rb if r not in ra]
total_diff += len(only_a) + len(only_b) + (0 if ta == tb else 1)
say(f'audit: v1 rows {len(ra)}, v2 rows {len(rb)} (expectations and observations); rows only in v1: {len(only_a)}; '
    f'only in v2: {len(only_b)}; same order: {"yes" if ra == rb else "NO"}')
say(f'    totals v1: {ta}')
say(f'    totals v2: {tb}')
for r in only_a[:20]:
    say(f'    only v1: {r[:300]}')
for r in only_b[:20]:
    say(f'    only v2: {r[:300]}')
say(f'RESULT: {"NO DIFFERENCE between the v1 and the v2 runs (after the normalisations)" if total_diff == 0 else str(total_diff) + " DIFFERENCES"}')
OUT.close()
