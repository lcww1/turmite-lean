"""compare_r1_r2.py -- Phase 2 (kie): what differs between the Phase 1 results (v1, scratch layout A/...) and the Phase 2
results (v2, A/r2/... and A/guard_*_r2). Reads only; writes A/compare_r1_r2_output.txt (mode 'x'). ASCII.
  K: the genuine outputs of the full runs (R-all: all fourteen files; X-forbidden, X-missing: the stream and transcript;
     X-axiom: the transcript), the R-prod-stage stream and transcript, the last lines of every full run and of every
     stage-level control, the X-evidence rows (the last line of the repaired block, the parent's exit), the codec file.
  Guard: per mode, the runs in order (case, version, EVIDENCE with the replica path normalised), their observed outcome,
     exit status, standard error (replica path normalised), shim lines and the expectation met.
"""
import glob, json, os, re, sys

A = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
R2 = os.path.join(A, 'r2')
OUT = open(os.path.join(A, 'compare_r1_r2_output.txt'), 'x', encoding='utf-8')
DIFF = []


def say(s=''):
    OUT.write(s + '\n')
    print(s)


def one(pattern):
    hits = sorted(glob.glob(pattern))
    assert len(hits) == 1, (pattern, hits)
    return hits[0]


def same(label, a, b):
    x, y = open(a, 'rb').read(), open(b, 'rb').read()
    ok = x == y
    say(f'  {"same   " if ok else "DIFFERS"} {label}: {len(x)} B vs {len(y)} B')
    if not ok:
        DIFF.append(label)


say('== K: the genuine outputs, Phase 1 against Phase 2')
for prefix, files in (('kie_r_all_', None), ('kie_x_forbidden_', ['plateau_terminal_sliding_kernel_identities.txt',
                       'plateau_terminal_sliding_kernel_axiom_audit.txt']), ('kie_x_missing_', ['plateau_terminal_sliding_kernel_identities.txt',
                       'plateau_terminal_sliding_kernel_axiom_audit.txt']), ('kie_x_axiom_', ['plateau_terminal_sliding_kernel_axiom_audit.txt'])):
    d1 = one(os.path.join(A, 'iso', 'docs', prefix + '*_evidence'))
    d2 = one(os.path.join(R2, 'iso', 'docs', prefix + '*_evidence'))
    names = sorted(os.listdir(d1)) if files is None else files
    if files is None:
        say(f'  {prefix}: the file lists are equal: {sorted(os.listdir(d1)) == sorted(os.listdir(d2))} ({len(names)} files)')
    for n in names:
        same(f'{prefix} {n}', os.path.join(d1, n), os.path.join(d2, n))
p1 = one(os.path.join(A, 'stage', 'prodstage_2*'))
p2 = one(os.path.join(R2, 'stage', 'prodstage_2*'))
for n in ('plateau_terminal_sliding_kernel_identities.txt', 'plateau_terminal_sliding_kernel_axiom_audit.txt'):
    same(f'R-prod-stage {n}', os.path.join(p1, n), os.path.join(p2, n))


def last_lines(logdir):
    rows = {}
    for p in sorted(glob.glob(os.path.join(logdir, '*.txt'))):
        sub = re.sub(r'^\d{8}T\d{6}Z_', '', os.path.basename(p))[:-4]
        txt = open(p, encoding='utf-8').read()
        keep = [l for l in txt.splitlines() if l.startswith(('  EXPECT', 'RESULT', '  FULL RUN', '  FULL PARENT RUN'))]
        rows[sub] = keep
    return rows


say('')
say('== K: the expectation lines of every invocation (times and run-specific paths removed)')
norm = lambda s: re.sub(r'[0-9]+\.[0-9] s', '<t> s', re.sub(r'/private/\S+', '<path>', re.sub(r'\d{8}T\d{6}Z?|\d{8}t\d{6}', '<stamp>', s)))
r1, r2 = last_lines(os.path.join(A, 'logs')), last_lines(os.path.join(R2, 'logs'))
for sub in sorted(set(r1) | set(r2)):
    a, b = [norm(l) for l in r1.get(sub, [])], [norm(l) for l in r2.get(sub, [])]
    if sub not in r1 or sub not in r2:
        say(f'  only in Phase {"1" if sub in r1 else "2"}: {sub} ({len(r1.get(sub, r2.get(sub, [])))} lines)')
        continue
    if a == b:
        say(f'  same    {sub}: {len(a)} lines')
    else:
        say(f'  DIFFERS {sub}:')
        DIFF.append('log ' + sub)
        for x, y in zip(a, b):
            if x != y:
                say(f'      Phase 1: {x[:230]}')
                say(f'      Phase 2: {y[:230]}')
        if len(a) != len(b):
            say(f'      line counts {len(a)} vs {len(b)}')
say('')
say('== K: X-evidence rows (the repaired block\'s last line with folder paths removed; the parent\'s exit)')
e1 = json.load(open(one(os.path.join(A, 'derived', 'evidence_*', 'results.json')), encoding='utf-8'))
e2 = json.load(open(one(os.path.join(R2, 'derived', 'evidence_*', 'results.json')), encoding='utf-8'))
key = lambda r: (r['id'], r['what'], r['intended'], norm(r.get('repaired_last', '')), r.get('parent_exit'), r['met'])
diffs = [(x['id'], y['id']) for x, y in zip(e1, e2) if key(x) != key(y)]
say(f'  {len(e1)} rows in Phase 1, {len(e2)} in Phase 2; rows that differ: {diffs}')
if diffs or len(e1) != len(e2):
    DIFF.append('X-evidence rows')
say('')
say('== Guard: per mode, every run in order, Phase 1 against Phase 2')
for mode in ('cs', 'ci'):
    g1 = json.load(open(os.path.join(A, f'guard_{mode}_r1', 'out', 'guard_results.json'), encoding='utf-8'))
    g2 = json.load(open(os.path.join(A, f'guard_{mode}_r2', 'out', 'guard_results.json'), encoding='utf-8'))
    rep = lambda run: lambda s: (s or '').replace(os.path.join(A, f'guard_{mode}_{run}', 'mnt', 'work', 'replica'), '@REP@')
    def k(r, run):
        f = rep(run)
        return (r['case'], r['version'], f(r['evidence']) if r['evidence'] else r['evidence'], r['observed'], r['code'],
                f(r['stderr']), tuple(r['shim_lines']), r['met'], r['mode_before'], tuple(r['docs_before']))
    a, b = [k(r, 'r1') for r in g1['runs']], [k(r, 'r2') for r in g2['runs']]
    d = [i for i, (x, y) in enumerate(zip(a, b)) if x != y]
    say(f'  {mode.upper()}: {len(a)} runs in Phase 1, {len(b)} in Phase 2; runs that differ (case, version, EVIDENCE, outcome, '
        f'exit, stderr, shim lines, expectation, mode check, docs/ listing): {len(d)}')
    for i in d[:20]:
        say(f'    run {i}: {a[i][:2]} -> Phase 1 {a[i][3:5]} / Phase 2 {b[i][3:5]}')
    if d or len(a) != len(b):
        DIFF.append(f'guard {mode}')
say('')
say('RESULT: ' + ('NOTHING DIFFERS beyond times, stamps and run-specific paths' if not DIFF else 'DIFFERENCES: ' + ', '.join(DIFF)))
OUT.close()
