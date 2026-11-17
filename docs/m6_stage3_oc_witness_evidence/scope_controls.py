"""Negative controls of scope_scan.py (m6-stage3-oc-witness); each must exit 1. Reads the three placed modules, a
printed-statements file and a conformance output; writes only scratch copies and the record. No Lean is run;
nothing is evaluated; the mutated copies are scanned as text and never compiled.
  NC1: a copy of the three modules in which the statement of [S24] stage3_witness_symbol has its stage index 3
       replaced by the next index (the text `lapIter 3 blank (-1, 1) = 1` becomes the same text with the following
       numeral; the replacement numeral is assembled at run time, so this script's source names no index beyond 3);
  NC2: a copy of the printed statements with the `¬` removed from the printed [S28]
       stage3_odd_cell_off_origin_curve (scope_nc2.py), scanned together with the conformance output;
  NC3: a copy of the three modules in which the proof of [S10] exists_lap_blankStage2 no longer uses
       exists_lap_of_first_return (that name replaced, in that proof only, by exists_lap_by_other_means).
Usage: python3 -I scope_controls.py <scratch work dir> <statements_s9.md> <theorem_statements.txt> <conformance output> <record> <time>
(scope_scan.py and scope_nc2.py are taken from the directory of this script.)"""
import os, shutil, subprocess, sys
S, stmts_md, stmts, conf, record, when = sys.argv[1:7]
T = os.path.dirname(os.path.abspath(__file__))
REPO_MODS = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity'
MODS = ['LapTrace', 'BlankEarlyStages', 'Stage3Witness']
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
lines = [f'Negative controls of scope_scan.py (m6-stage3-oc-witness), run {when} on scratch copies; each must exit 1.', '']
results = []
d1 = os.path.join(S, 'scope_nc1')
copy_mods(d1)
nxt = str(3 + 1)
mutate(d1, 'Stage3Witness', 'theorem stage3_witness_symbol : lapIter 3 blank (-1, 1) = 1 :=',
       'theorem stage3_witness_symbol : lapIter ' + nxt + ' blank (-1, 1) = 1 :=')
lines.append('NC1: a copy of the three new modules (scratch scope_nc1/) in which the statement of stage3_witness_symbol '
             'names the stage after 3 instead of stage 3 (text only; never compiled). Lines that differ from the placed '
             'modules:')
lines += differing(d1)
code, out = scan([d1])
lines.append(f'scope_scan.py on the NC1 copy: exit {code} (observed); its output:')
lines += out.rstrip('\n').split('\n')
lines.append('')
results.append(code)
p2 = os.path.join(S, 'scope_nc2_statements.txt')
r = subprocess.run(['python3', '-I', os.path.join(T, 'scope_nc2.py'), stmts, p2], capture_output=True, text=True)
assert r.returncode == 0, r.stderr
lines.append('NC2: a copy of the printed statements with the `¬` removed from the printed stage3_odd_cell_off_origin_curve '
             'by scope_nc2.py:')
lines += r.stdout.rstrip('\n').split('\n')
code, out = scan([REPO_MODS, p2, conf])
lines.append('scope_scan.py with the placed modules, the NC2 copy and the conformance output: exit %d (observed); its output:' % code)
lines += out.rstrip('\n').split('\n')
lines.append('')
results.append(code)
d3 = os.path.join(S, 'scope_nc3')
copy_mods(d3)
mutate(d3, 'BlankEarlyStages',
       'theorem exists_lap_blankStage2 : ∃ lap : Lap blankStage2, lap.length = 20 :=\n'
       '  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)',
       'theorem exists_lap_blankStage2 : ∃ lap : Lap blankStage2, lap.length = 20 :=\n'
       '  exists_lap_by_other_means _ _ (by decide) (by decide) (by decide)')
lines.append('NC3: a copy of the three new modules (scratch scope_nc3/) in which the proof of [S10] exists_lap_blankStage2 '
             'no longer uses exists_lap_of_first_return (replaced, in that proof only, by exists_lap_by_other_means; text '
             'only, never compiled). Lines that differ from the placed modules:')
lines += differing(d3)
code, out = scan([d3])
lines.append(f'scope_scan.py on the NC3 copy: exit {code} (observed); its output:')
lines += out.rstrip('\n').split('\n')
results.append(code)
lines.append('')
lines.append('exit statuses NC1, NC2, NC3: %s (each must be 1): %s' % (results, 'all as required' if results == [1, 1, 1] else 'NOT as required'))
open(record, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print('\n'.join(lines[-1:]))
sys.exit(0 if results == [1, 1, 1] else 1)
