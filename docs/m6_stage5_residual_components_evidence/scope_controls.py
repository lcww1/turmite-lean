"""Negative controls of scope_scan.py (m6-stage5-residual-components); each must exit 1. Reads the two placed modules, a
printed-statements file and a conformance output; writes only scratch copies and the record. No Lean is run; nothing is
evaluated; the mutated copies are scanned as TEXT and never compiled. Adapted from
docs/m6_stage3_residual_components_evidence/scope_controls.py, with the five controls of the sealed note (N3):
  NC1: a copy of the two modules in which the stage index of [S10] lapIter_five_blank is replaced by a numeral >= 6 (the
       numeral is assembled at run time, so this script's source names no stage beyond 5);
  NC2: a copy of the two modules with the text `lapSymbols` applied to the stage-5 field inserted into a proof line of
       BlankStage45.lean (the proof of [S10]; the text is assembled at run time);
  NC3: a copy of the printed statements with the `¬` removed from the printed [S17] stage5_no_allOddCornerFreeResidual
       (scope_nc3.py), scanned together with the conformance output;
  NC4: a copy of the two modules with a `.2.2` projection (a lookahead conjunct of StageAnchorFree) inserted into the proof
       of [S16] allOddCornerFreeResidual_own_cell (the lookahead guard);
  NC5: a copy of the two modules in which the proof of [S19] blankResidualOccurrence_lower_bound no longer names
       no_blankResidualOccurrence_three (replaced, in that proof only, by no_blankResidualOccurrence_three_by_other_means).
For each control the record also lists the PROBLEM lines of the scan, so that the reason of the failure is visible.
Usage: python3 -I scope_controls.py <scratch work dir> <statements_s9.md> <theorem_statements.txt> <conformance output> <record> <time>
(scope_scan.py and scope_nc3.py are taken from the directory of this script.)"""
import os, shutil, subprocess, sys
S, stmts_md, stmts, conf, record, when = sys.argv[1:7]
T = os.path.dirname(os.path.abspath(__file__))
REPO_MODS = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity'
MODS = ['BlankStage45', 'Stage5ResidualTarget']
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
def problems(out):
    return [l for l in out.rstrip('\n').split('\n') if l.startswith('PROBLEM') or l.startswith('SCOPE SCAN')]
lines = [f'Negative controls of scope_scan.py (m6-stage5-residual-components), run {when} on scratch copies; each must exit 1.', '']
results = []
# NC1
d1 = os.path.join(S, 'scope_nc1')
copy_mods(d1)
nxt = str(5 + 1)
mutate(d1, 'BlankStage45', 'theorem lapIter_five_blank : lapIter 5 blank = blankStage5 :=',
       'theorem lapIter_five_blank : lapIter ' + nxt + ' blank = blankStage5 :=')
lines.append('NC1: a copy of the two new modules (scratch scope_nc1/) in which the statement of lapIter_five_blank names a stage '
             'index >= 6 instead of 5 (assembled at run time; text only, never compiled). Lines that differ from the placed modules:')
lines += differing(d1)
code, out = scan([d1])
lines.append(f'scope_scan.py on the NC1 copy: exit {code} (observed); its PROBLEM lines:')
lines += problems(out)
lines.append('')
results.append(code)
# NC2
d2 = os.path.join(S, 'scope_nc2')
copy_mods(d2)
inserted = 'lapSymbols blankStage' + str(4 + 1)
mutate(d2, 'BlankStage45',
       '  (lapIter_succ\' 4 blank).trans ((congrArg lapSymbols lapIter_four_blank).trans lapSymbols_blankStage4)\n',
       '  (lapIter_succ\' 4 blank).trans ((congrArg lapSymbols lapIter_four_blank).trans lapSymbols_blankStage4) (' + inserted + ')\n')
lines.append('NC2: a copy of the two new modules (scratch scope_nc2/) with the text `lapSymbols` applied to the stage-5 field inserted '
             'into the proof line of lapIter_five_blank (assembled at run time; text only, never compiled). Lines that differ:')
lines += differing(d2)
code, out = scan([d2])
lines.append(f'scope_scan.py on the NC2 copy: exit {code} (observed); its PROBLEM lines:')
lines += problems(out)
lines.append('')
results.append(code)
# NC3
p3 = os.path.join(S, 'scope_nc3_statements.txt')
r = subprocess.run(['python3', '-I', os.path.join(T, 'scope_nc3.py'), stmts, p3], capture_output=True, text=True)
assert r.returncode == 0, r.stderr
lines.append('NC3: a copy of the printed statements with the `¬` removed from the printed stage5_no_allOddCornerFreeResidual '
             'by scope_nc3.py:')
lines += r.stdout.rstrip('\n').split('\n')
code, out = scan([REPO_MODS, p3, conf])
lines.append('scope_scan.py with the placed modules, the NC3 copy and the conformance output: exit %d (observed); its PROBLEM lines:' % code)
lines += problems(out)
lines.append('')
results.append(code)
# NC4
d4 = os.path.join(S, 'scope_nc4')
copy_mods(d4)
mutate(d4, 'Stage5ResidualTarget', '(hK p.cell p.side (.refl _)).2.1⟩', '(hK p.cell p.side (.refl _)).2.2.1⟩')
lines.append('NC4: a copy of the two new modules (scratch scope_nc4/) with a `.2.2` projection (a lookahead conjunct of '
             'StageAnchorFree) inserted into the proof of allOddCornerFreeResidual_own_cell (text only, never compiled). '
             'Lines that differ:')
lines += differing(d4)
code, out = scan([d4])
lines.append(f'scope_scan.py on the NC4 copy: exit {code} (observed); its PROBLEM lines:')
lines += problems(out)
lines.append('')
results.append(code)
# NC5
d5 = os.path.join(S, 'scope_nc5')
copy_mods(d5)
mutate(d5, 'Stage5ResidualTarget', 'exact absurd h (no_blankResidualOccurrence_three p)',
       'exact absurd h (no_blankResidualOccurrence_three_by_other_means p)')
lines.append('NC5: a copy of the two new modules (scratch scope_nc5/) in which the proof of blankResidualOccurrence_lower_bound no '
             'longer names no_blankResidualOccurrence_three (text only, never compiled). Lines that differ:')
lines += differing(d5)
code, out = scan([d5])
lines.append(f'scope_scan.py on the NC5 copy: exit {code} (observed); its PROBLEM lines:')
lines += problems(out)
results.append(code)
lines.append('')
lines.append('exit statuses NC1, NC2, NC3, NC4, NC5: %s (each must be 1): %s'
             % (results, 'all as required' if results == [1, 1, 1, 1, 1] else 'NOT as required'))
open(record, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print('\n'.join(lines[-1:]))
sys.exit(0 if results == [1, 1, 1, 1, 1] else 1)
