"""Negative controls of scope_scan.py (m6-stage9-residual-components); each must exit 1. Reads the two placed modules, a
printed-statements file, a conformance output and a Lean-level negative-control file; writes only scratch TEXT copies and
the record. No Lean is run; nothing is evaluated; the mutated copies are scanned as TEXT, are never compiled, elaborated or
passed to lake or lean, and are kept under names that do not end in `.lean` (modules as <name>.lean.txt). Adapted by this
milestone's agent from docs/m6_stage7_residual_components_evidence/scope_controls.py, with the six controls of the sealed
note (N3):
  NC1: a copy of the two modules in which the stage index of [S7] lapIter_nine_blank (in BlankStage89) is replaced by a
       numeral >= 10 (the numeral is assembled at run time, so this script's source names no stage beyond 9);
  NC2: a copy of the two modules with the text `lapSymbols` applied to the stage-9 field inserted into a proof line of
       BlankStage89 (the proof of [S7]; the text is assembled at run time);
  NC3: a copy of the printed statements with the `¬` removed from the printed [S16] stage9_no_allOddCornerFreeResidual
       (scope_nc3.py), scanned together with the conformance output;
  NC4: a copy of the two modules with a `.2.2` projection (a lookahead conjunct of StageAnchorFree) inserted into the proof
       of [S16] stage9_no_allOddCornerFreeResidual in Stage9ResidualTarget (the lookahead guard);
  NC5: a copy of the two modules in which the proof of [S18] blankResidualOccurrence_lower_bound_eleven no longer names
       no_blankResidualOccurrence_nine (replaced, in that proof only, by no_blankResidualOccurrence_nine_by_other_means);
  NC6: a copy of the Lean-level negative-control file in which the stage numeral of one control (N4, `lapIter 8 blank`)
       is replaced by a numeral >= 10 (assembled at run time), scanned by rule (f).
For each control the record also lists the PROBLEM lines of the scan, so that the reason of the failure is visible.
Usage: python3 -I scope_controls.py <scratch work dir> <statements_s9.md> <theorem_statements.txt> <conformance output>
       <negative-control file> <record> <time>
(scope_scan.py and scope_nc3.py are taken from the directory of this script.)"""
import os, shutil, subprocess, sys
S, stmts_md, stmts, conf, negfile, record, when = sys.argv[1:8]
T = os.path.dirname(os.path.abspath(__file__))
REPO_MODS = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity'
MODS = ['BlankStage89', 'Stage9ResidualTarget']
SCAN = os.path.join(T, 'scope_scan.py')
def copy_mods(d):
    assert not os.path.lexists(d), d
    os.makedirs(d)
    for m in MODS:
        shutil.copyfile(f'{REPO_MODS}/{m}.lean', f'{d}/{m}.lean.txt')
def mutate(d, mod, old, new):
    p = f'{d}/{mod}.lean.txt'
    t = open(p, encoding='utf-8').read()
    assert t.count(old) == 1, (old, t.count(old))
    open(p, 'w', encoding='utf-8').write(t.replace(old, new))
def differing(d):
    out = []
    for m in MODS:
        a = open(f'{REPO_MODS}/{m}.lean', encoding='utf-8').read().split('\n')
        b = open(f'{d}/{m}.lean.txt', encoding='utf-8').read().split('\n')
        dl = [(k + 1, x, y) for k, (x, y) in enumerate(zip(a, b)) if x != y]
        if len(a) != len(b):
            dl.append(('length', len(a), len(b)))
        if not dl:
            out.append(f'  {m}.lean.txt: identical copy')
        for k, x, y in dl:
            out.append(f'  {m}.lean.txt line {k}, placed: {x}')
            out.append(f'  {m}.lean.txt line {k}, copy:   {y}')
    return out
def scan(args):
    r = subprocess.run(['python3', '-I', SCAN, stmts_md] + args, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr
def problems(out):
    return [l for l in out.rstrip('\n').split('\n') if l.startswith('PROBLEM') or l.startswith('SCOPE SCAN')]
lines = [f'Negative controls of scope_scan.py (m6-stage9-residual-components), run {when} on scratch TEXT copies (never '
         'compiled; none ends in .lean); each must exit 1.', '']
results = []
# NC1
d1 = os.path.join(S, 'scope_nc1')
copy_mods(d1)
nxt = str(9 + 1)
mutate(d1, 'BlankStage89', 'theorem lapIter_nine_blank : lapIter 9 blank = blankStage9 :=',
       'theorem lapIter_nine_blank : lapIter ' + nxt + ' blank = blankStage9 :=')
lines.append('NC1: a copy of the two new modules (scratch scope_nc1/, *.lean.txt) in which the statement of lapIter_nine_blank '
             'names a stage index >= 10 instead of 9 (assembled at run time; text only, never compiled). Lines that differ '
             'from the placed modules:')
lines += differing(d1)
code, out = scan([d1])
lines.append(f'scope_scan.py on the NC1 copy: exit {code} (observed); its PROBLEM lines:')
lines += problems(out)
lines.append('')
results.append(code)
# NC2
d2 = os.path.join(S, 'scope_nc2')
copy_mods(d2)
inserted = 'lapSymbols blankStage' + str(8 + 1)
mutate(d2, 'BlankStage89',
       '  (lapIter_succ\' 8 blank).trans ((congrArg lapSymbols lapIter_eight_blank).trans lapSymbols_blankStage8)\n',
       '  (lapIter_succ\' 8 blank).trans ((congrArg lapSymbols lapIter_eight_blank).trans lapSymbols_blankStage8) (' + inserted + ')\n')
lines.append('NC2: a copy of the two new modules (scratch scope_nc2/, *.lean.txt) with the text `lapSymbols` applied to the '
             'stage-9 field inserted into the proof line of lapIter_nine_blank (assembled at run time; text only, never '
             'compiled). Lines that differ:')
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
lines.append('NC3: a copy of the printed statements with the `¬` removed from the printed stage9_no_allOddCornerFreeResidual '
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
mutate(d4, 'Stage9ResidualTarget', '  exact hoff (no_odd_cell_off_origin_curve_stage9 p.cell hodd)\n',
       '  have hla := (h.1 p.cell p.side (.refl _)).2.2.1\n  exact hoff (no_odd_cell_off_origin_curve_stage9 p.cell hodd)\n')
lines.append('NC4: a copy of the two new modules (scratch scope_nc4/, *.lean.txt) with a `.2.2` projection (a lookahead '
             'conjunct of StageAnchorFree) inserted into the proof of stage9_no_allOddCornerFreeResidual (text only, never '
             'compiled). Lines that differ:')
lines += differing(d4)
code, out = scan([d4])
lines.append(f'scope_scan.py on the NC4 copy: exit {code} (observed); its PROBLEM lines:')
lines += problems(out)
lines.append('')
results.append(code)
# NC5
d5 = os.path.join(S, 'scope_nc5')
copy_mods(d5)
mutate(d5, 'Stage9ResidualTarget', 'exact absurd h (no_blankResidualOccurrence_nine p)',
       'exact absurd h (no_blankResidualOccurrence_nine_by_other_means p)')
lines.append('NC5: a copy of the two new modules (scratch scope_nc5/, *.lean.txt) in which the proof of '
             'blankResidualOccurrence_lower_bound_eleven no longer names no_blankResidualOccurrence_nine (text only, never '
             'compiled). Lines that differ:')
lines += differing(d5)
code, out = scan([d5])
lines.append(f'scope_scan.py on the NC5 copy: exit {code} (observed); its PROBLEM lines:')
lines += problems(out)
lines.append('')
results.append(code)
# NC6
p6 = os.path.join(S, 'scope_nc6_negative_control.lean.txt')
assert not os.path.lexists(p6), p6
t6 = open(negfile, encoding='utf-8').read()
old6 = 'example : lapIter 8 blank = blankStage9 := lapIter_nine_blank'
assert t6.count(old6) == 1, t6.count(old6)
new6 = 'example : lapIter ' + str(9 + 1) + ' blank = blankStage9 := lapIter_nine_blank'
open(p6, 'w', encoding='utf-8').write(t6.replace(old6, new6))
dl6 = [(k + 1, x, y) for k, (x, y) in enumerate(zip(t6.split('\n'), open(p6, encoding='utf-8').read().split('\n'))) if x != y]
lines.append('NC6: a copy of the Lean-level negative-control file (scratch scope_nc6_negative_control.lean.txt) in which the '
             'stage numeral of the control N4 is replaced by a numeral >= 10 (assembled at run time; text only, never '
             'compiled). Lines that differ:')
for k, x, y in dl6:
    lines.append(f'  line {k}, original: {x}')
    lines.append(f'  line {k}, copy:     {y}')
code, out = scan([REPO_MODS, '--negative', p6])
lines.append('scope_scan.py with the placed modules and --negative on the NC6 copy: exit %d (observed); its PROBLEM lines:' % code)
lines += problems(out)
results.append(code)
lines.append('')
lines.append('exit statuses NC1, NC2, NC3, NC4, NC5, NC6: %s (each must be 1): %s'
             % (results, 'all as required' if results == [1, 1, 1, 1, 1, 1] else 'NOT as required'))
open(record, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print('\n'.join(lines[-1:]))
sys.exit(0 if results == [1, 1, 1, 1, 1, 1] else 1)
