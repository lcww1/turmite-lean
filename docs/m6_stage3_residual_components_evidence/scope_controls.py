"""Negative controls of scope_scan.py (m6-stage3-residual-components); each must exit 1. Reads the three placed modules,
a printed-statements file and a conformance output; writes only scratch copies and the record. No Lean is run; nothing
is evaluated; the mutated copies are scanned as text and never compiled. Adapted from
docs/m6_stage3_oc_witness_evidence/scope_controls.py (the four controls of the sealed note):
  NC1: a copy of the three modules in which the statement of [S37] no_blankResidualOccurrence_three has its stage
       index 3 replaced by the next index (the replacement numeral is assembled at run time, so this script's source
       names no index beyond 3);
  NC2: a copy of the printed statements with the `¬` removed from the printed [S35]
       stage3_no_allOddCornerFreeResidual (scope_nc2.py), scanned together with the conformance output;
  NC3: a copy of the three modules in which the proof of [S8] stage3_component_iff no longer names
       stage3_loop_orbits (that name replaced, in that proof only, by stage3_loop_orbits_by_other_means);
  NC4: a copy of the three modules in which a `.2.2` projection (the lookahead conjuncts of StageAnchorFree) is
       inserted into the proof of [S34] stage3_candidates_not_stageAnchorFree (the lookahead guard).
For each control the record also lists the PROBLEM lines of the scan, so that the reason of the failure is visible.
Usage: python3 -I scope_controls.py <scratch work dir> <statements_s9.md> <theorem_statements.txt> <conformance output> <record> <time>
(scope_scan.py and scope_nc2.py are taken from the directory of this script.)"""
import os, shutil, subprocess, sys
S, stmts_md, stmts, conf, record, when = sys.argv[1:7]
T = os.path.dirname(os.path.abspath(__file__))
REPO_MODS = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity'
MODS = ['AllLeftLoops', 'Stage3Components', 'Stage3ResidualTarget']
SCAN = os.path.join(T, 'scope_scan.py')
def copy_mods(d):
    assert not os.path.lexists(d), d
    os.makedirs(d)
    for m in MODS:
        shutil.copyfile(f'{REPO_MODS}/{m}.lean', f'{d}/{m}.lean')
def mutate(d, mod, old, new):
    p = f'{d}/{mod}.lean'
    t = open(p, encoding='utf-8').read()
    assert t.count(old) == 1, (old, t.count(old))
    open(p, 'w', encoding='utf-8').write(t.replace(old, new))
def differing(d):
    out = []
    for m in MODS:
        a = open(f'{REPO_MODS}/{m}.lean', encoding='utf-8').read().split('\n')
        b = open(f'{d}/{m}.lean', encoding='utf-8').read().split('\n')
        dl = [(k + 1, x, y) for k, (x, y) in enumerate(zip(a, b)) if x != y]
        if len(a) != len(b):
            dl.append(('length', len(a), len(b)))
        if not dl:
            out.append(f'  {m}.lean: identical copy')
        for k, x, y in dl:
            out.append(f'  {m}.lean line {k}, placed: {x}')
            out.append(f'  {m}.lean line {k}, copy:   {y}')
    return out
def scan(args):
    r = subprocess.run(['python3', '-I', SCAN, stmts_md] + args, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr
lines = [f'Negative controls of scope_scan.py (m6-stage3-residual-components), run {when} on scratch copies; each must exit 1.', '']
results = []
d1 = os.path.join(S, 'scope_nc1')
copy_mods(d1)
nxt = str(3 + 1)
mutate(d1, 'Stage3ResidualTarget',
       'theorem no_blankResidualOccurrence_three : ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 3 p :=',
       'theorem no_blankResidualOccurrence_three : ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence ' + nxt + ' p :=')
lines.append('NC1: a copy of the three new modules (scratch scope_nc1/) in which the statement of no_blankResidualOccurrence_three '
             'names the stage after 3 instead of stage 3 (text only; never compiled). Lines that differ from the placed '
             'modules:')
lines += differing(d1)
code, out = scan([d1])
lines.append(f'scope_scan.py on the NC1 copy: exit {code} (observed); its PROBLEM lines:')
lines += [l for l in out.rstrip('\n').split('\n') if l.startswith('PROBLEM') or l.startswith('SCOPE SCAN')]
lines.append('')
results.append(code)
p2 = os.path.join(S, 'scope_nc2_statements.txt')
r = subprocess.run(['python3', '-I', os.path.join(T, 'scope_nc2.py'), stmts, p2], capture_output=True, text=True)
assert r.returncode == 0, r.stderr
lines.append('NC2: a copy of the printed statements with the `¬` removed from the printed stage3_no_allOddCornerFreeResidual '
             'by scope_nc2.py:')
lines += r.stdout.rstrip('\n').split('\n')
code, out = scan([REPO_MODS, p2, conf])
lines.append('scope_scan.py with the placed modules, the NC2 copy and the conformance output: exit %d (observed); its PROBLEM lines:' % code)
lines += [l for l in out.rstrip('\n').split('\n') if l.startswith('PROBLEM') or l.startswith('SCOPE SCAN')]
lines.append('')
results.append(code)
d3 = os.path.join(S, 'scope_nc3')
copy_mods(d3)
mutate(d3, 'Stage3Components', '  rw [stage3_connected_iff, stage3_loop_orbits c hc]\n',
       '  rw [stage3_connected_iff, stage3_loop_orbits_by_other_means c hc]\n')
lines.append('NC3: a copy of the three new modules (scratch scope_nc3/) in which the proof of [S8] stage3_component_iff no '
             'longer names stage3_loop_orbits (text only, never compiled). Lines that differ from the placed modules:')
lines += differing(d3)
code, out = scan([d3])
lines.append(f'scope_scan.py on the NC3 copy: exit {code} (observed); its PROBLEM lines:')
lines += [l for l in out.rstrip('\n').split('\n') if l.startswith('PROBLEM') or l.startswith('SCOPE SCAN')]
lines.append('')
results.append(code)
d4 = os.path.join(S, 'scope_nc4')
copy_mods(d4)
mutate(d4, 'Stage3ResidualTarget', '  · exact (hK pr.2 s hs).2.1 (stage3_inner_gamma_cell pr hpr hin)\n',
       '  · exact (hK pr.2 s hs).2.2.1 (stage3_inner_gamma_cell pr hpr hin)\n')
lines.append('NC4: a copy of the three new modules (scratch scope_nc4/) with a `.2.2` projection (a lookahead conjunct of '
             'StageAnchorFree) inserted into the proof of [S34] stage3_candidates_not_stageAnchorFree (text only, never '
             'compiled). Lines that differ from the placed modules:')
lines += differing(d4)
code, out = scan([d4])
lines.append(f'scope_scan.py on the NC4 copy: exit {code} (observed); its PROBLEM lines:')
lines += [l for l in out.rstrip('\n').split('\n') if l.startswith('PROBLEM') or l.startswith('SCOPE SCAN')]
results.append(code)
lines.append('')
lines.append('exit statuses NC1, NC2, NC3, NC4: %s (each must be 1): %s'
             % (results, 'all as required' if results == [1, 1, 1, 1] else 'NOT as required'))
open(record, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print('\n'.join(lines[-1:]))
sys.exit(0 if results == [1, 1, 1, 1] else 1)
