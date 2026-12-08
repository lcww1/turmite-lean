#!/usr/bin/env python3
"""Orchestrator (ssc): make my_checker_sample_ssc.py from my sample of the previous Lean round's checker
(review_lrs/my_checker_sample_lrs.py): textual replacements, each asserted to apply (the count is printed), for the
cases carried over, then the cases NEW in this round (two defining modules) appended. Text only; runs nothing.
usage: python3 -I make_my_sample_ssc.py"""
import pathlib
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC = SP / 'review_lrs' / 'my_checker_sample_lrs.py'
OUT = SP / 'review_ssc' / 'my_checker_sample_ssc.py'
assert not OUT.exists()
t = SRC.read_text(encoding='utf-8')
head_end = t.index('import os, shutil, subprocess, sys')
NEW_HEAD = '''#!/usr/bin/env python3
"""Orchestrator (the south support side and the shared base curve): my own sample of the focused driver's checker
(scripts/plateau_south_support_side/check_outputs.py), independent of the subagent's controls. WRITTEN BEFORE I SAW
THE DRIVER (while my nanoda check ran, before the Phase 2 brief was sent): cases S1-S15, T1-T17, N1-N7, U1-U11, V1-V2,
L1 and X1-X9 are those of my sample of the previous Lean round's checker, renamed (the first target is now
topRight_cell_south_support_side of the module SouthSide, the second topRight_cell_shared_base_curve of the module
SharedBaseCurve; the scan cases use scratch copies of SouthSide.lean, X9 one of SharedBaseCurve.lean; S12 and L1 change
the FIRST of the two places `u < v`, X5 changes `∃ y b`); cases Y1-Y9 are new in this round, address the TWO defining
modules, and are named neither in my Phase 2 brief nor in the earlier sample. Each case copies the five outputs of a
genuine run into its own scratch directory, changes them, and runs the checker (`python3 -I`), the only process this
script starts. L1 runs a scratch COPY of the checker beside a changed copy of the expected statements. Nothing in the
repository is written. Each case states what a checker that establishes the driver's claims should do (REJECT or
ACCEPT) and what this one did.
usage: python3 -I my_checker_sample_ssc.py <genuine output dir> <new scratch dir> <label>"""
'''
t = NEW_HEAD + t[head_end:]
REPS = [
    ('plateau_lower_row_separation', 'plateau_south_support_side'),
    ('PlateauLowerRowSeparation', 'PlateauSouthSupportSide'),
    ('topRight_cell_not_connected_lower_support', 'topRight_cell_south_support_side'),
    ('singlePass_support_side', 'topRight_cell_shared_base_curve'),
    # the module of the second target's extra record (X7) first, then every other record of the sample
    ("rows, TARGET2 + ['extra_user'], 'TopRightCell')", "rows, TARGET2 + ['extra_user'], 'SharedBaseCurve')"),
    ("'TopRightCell')\n", "'SouthSide')\n"),
    ("rows[0][3] = enc(NS + ['TopRightCell', 'Sub'])", "rows[0][3] = enc(NS + ['SouthSide', 'Sub'])"),
    ("...PlateauSouthSupportSide.TopRightCell.Sub", "...PlateauSouthSupportSide.SouthSide.Sub"),
    ("# scan cases on scratch copies of TopRightCell.lean", "# scan cases on scratch copies of SouthSide.lean"),
    ("src = open(MODS + '/TopRightCell.lean', encoding='utf-8').read()",
     "src = open(MODS + '/SouthSide.lean', encoding='utf-8').read()\nsrc2 = open(MODS + '/SharedBaseCurve.lean', encoding='utf-8').read()"),
    ("    p = os.path.join(d, 'TopRightCell.lean')\n", "    p = os.path.join(d, 'SouthSide.lean')\n"),
    ("# further scan cases on scratch copies of TopRightCell.lean", "# further scan cases on scratch copies of SouthSide.lean"),
    # U11: the first target renamed throughout the copy of SouthSide.lean
    ("pp = os.path.join(dd, 'TopRightCell.lean')\nassert src.count('topRight_cell_south_support_side') >= 2\n"
     "open(pp, 'w', encoding='utf-8').write(src.replace('topRight_cell_south_support_side', 'topRight_cell_south_support_sideX'))",
     "pp = os.path.join(dd, 'SouthSide.lean')\nassert src.count('topRight_cell_south_support_side') >= 2\n"
     "open(pp, 'w', encoding='utf-8').write(src.replace('topRight_cell_south_support_side', 'topRight_cell_south_support_sideX'))"),
    # X9: the second target renamed throughout a copy of ITS module, SharedBaseCurve.lean
    ("pp = os.path.join(dd, 'TopRightCell.lean')\nassert src.count('topRight_cell_shared_base_curve') >= 2\n"
     "open(pp, 'w', encoding='utf-8').write(src.replace('topRight_cell_shared_base_curve', 'topRight_cell_shared_base_curveX'))",
     "pp = os.path.join(dd, 'SharedBaseCurve.lean')\nassert src2.count('topRight_cell_shared_base_curve') >= 2\n"
     "open(pp, 'w', encoding='utf-8').write(src2.replace('topRight_cell_shared_base_curve', 'topRight_cell_shared_base_curveX'))"),
    # S12: both captured statements hold `u < v`; the first place is changed
    ("s = open(p, encoding='utf-8').read()\nassert s.count('u < v') == 1\nopen(p, 'w', encoding='utf-8').write(s.replace('u < v', 'u ≤ v'))\n"
     "record('S12', 'the captured statement reads u ≤ v instead of u < v'",
     "s = open(p, encoding='utf-8').read()\nassert s.count('u < v') == 2\nopen(p, 'w', encoding='utf-8').write(s.replace('u < v', 'u ≤ v', 1))\n"
     "record('S12', 'the FIRST captured statement reads u ≤ v instead of u < v'"),
    # L1: likewise
    ("    assert s.count('u < v') == 1\n    open(p, 'w', encoding='utf-8').write(s.replace('u < v', 'u ≤ v'))",
     "    assert s.count('u < v') == 2\n    open(p, 'w', encoding='utf-8').write(s.replace('u < v', 'u ≤ v', 1))"),
    # X5: Lean prints the two existentials of the second statement as `∃ y b`
    ("assert b2.count('∃ b') == 1\nopen(p, 'w', encoding='utf-8').write(b1 + b2.replace('∃ b', '∀ b'))\n"
     "record('X5', 'the SECOND captured statement reads ∀ b instead of ∃ b'",
     "assert b2.count('∃ y b') == 1\nopen(p, 'w', encoding='utf-8').write(b1 + b2.replace('∃ y b', '∀ y b'))\n"
     "record('X5', 'the SECOND captured statement reads ∀ y b instead of ∃ y b'"),
    ("# ===================== cases NEW in this round (not named in my Phase 2 brief, not in the earlier sample) =====================",
     "# ===================== cases carried over from the round before the previous one ====================="),
    ("# ===================== cases NEW in this round: the SECOND target and the pair (written before I saw the driver) =====================",
     "# ===================== cases carried over from the previous round: the SECOND target and the pair ====================="),
]
for old, new in REPS:
    k = t.count(old)
    assert k >= 1, old[:70]
    t = t.replace(old, new)
    print('%3d x  %s' % (k, old[:90].replace('\n', ' / ')))
tail = t.index("\n\nbad = [r for r in results if not r[3]]")
NEW_CASES = r'''

# ===================== cases NEW in this round: the TWO defining modules (written before I saw the driver) =====================
MOD_A, MOD_B = enc(NS + ['SouthSide']), enc(NS + ['SharedBaseCurve'])
PRIV = '10/s:5f70726976617465'      # _private, four module components, 0, three namespace components, one short name


def modules_dir(name, names, extra=None):
    """A scratch directory holding copies of the named module files (and, if given, one extra file)."""
    m = os.path.join(OUT, name + '_modules')
    os.makedirs(m)
    for n in names:
        shutil.copyfile(os.path.join(MODS, n), os.path.join(m, n))
    if extra:
        open(os.path.join(m, extra), 'w', encoding='utf-8').write('-- an extra file\n')
    return m


# Y1 the FIRST public target's row attributed to the OTHER new module (a public name does not encode its module)
d = case_dir('Y1')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(rows) if r[4] == enc(TARGET))
assert rows[k][3] == MOD_A
rows[k][3] = MOD_B
store(d, recs, rows)
record('Y1', "the FIRST public target's row gives the module SharedBaseCurve (the table would misstate its defining module)", 'REJECT', *run(['check', d, MODS]))

# Y2 a PRIVATE declaration of SouthSide attributed to SharedBaseCurve (its private name encodes SouthSide)
d = case_dir('Y2')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(rows) if r[4].startswith(PRIV) and r[3] == MOD_A)
rows[k][3] = MOD_B
store(d, recs, rows)
record('Y2', "a private declaration of SouthSide whose row gives the module SharedBaseCurve", 'REJECT', *run(['check', d, MODS]))

# Y3 the module source directory holds only ONE of the two module files
d = case_dir('Y3')
record('Y3', 'the module source directory holds SouthSide.lean only (rows name a module without a file there)', 'REJECT',
       *run(['check', d, modules_dir('Y3', ['SouthSide.lean'])]))

# Y4 the module source directory holds a third file
d = case_dir('Y4')
record('Y4', 'the module source directory holds a third file Extra.lean (a module file without a row)', 'REJECT',
       *run(['check', d, modules_dir('Y4', ['SouthSide.lean', 'SharedBaseCurve.lean'], 'Extra.lean')]))

# Y5 every record of the module SharedBaseCurve removed consistently (the signature file untouched)
d = case_dir('Y5')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
keep = [i for i, r in enumerate(rows) if r[3] != MOD_B]
assert 0 < len(keep) < len(rows)
store(d, [recs[i] for i in keep], [rows[i] for i in keep])
record('Y5', 'all %d records of the module SharedBaseCurve removed consistently' % (len(rows) - len(keep)), 'REJECT', *run(['check', d, MODS]))

# Y6 every record of SharedBaseCurve removed AND the module directory reduced to SouthSide.lean (a one-module audit
# presented as the whole): the second target is then missing
d = case_dir('Y6')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
keep = [i for i, r in enumerate(rows) if r[3] != MOD_B]
store(d, [recs[i] for i in keep], [rows[i] for i in keep])
record('Y6', 'the records of SharedBaseCurve removed and the module directory reduced to SouthSide.lean', 'REJECT',
       *run(['check', d, modules_dir('Y6', ['SouthSide.lean'])]))

# Y7 the scan on the two genuine modules together
record('Y7', 'the two genuine modules, in the module role', 'ACCEPT',
       *run(['scan', '--module', MODS + '/SouthSide.lean', '--module', MODS + '/SharedBaseCurve.lean']))

# Y8 a public theorem with the FIRST target's short name added to a copy of the OTHER module (two modules of one
# namespace cannot both declare it: Lean refuses the second declaration when it builds the importing module; the
# question here is what the lexical scan does)
dd = os.path.join(sd, 'Y8')
os.makedirs(dd)
pp = os.path.join(dd, 'SharedBaseCurve.lean')
anchor2 = '\n#print ' + 'axioms topRight_cell_shared_base_curve\n'
assert src2.count(anchor2) == 1
open(pp, 'w', encoding='utf-8').write(src2.replace(anchor2, '\ntheorem topRight_cell_south_support_side : True := trivial' + anchor2))
record('Y8', "a copy of SharedBaseCurve.lean that also declares a public theorem with the FIRST target's short name", 'REJECT',
       *run(['scan', '--module', MODS + '/SouthSide.lean', '--module', pp]))

# Y9 a consistent extra private record whose private name and row name a module that has no file in the directory
d = case_dir('Y9')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, ['_private'] + NS + ['Other', 0] + NS + ['extra_private'], 'Other')
store(d, recs + [rec], rows + [row])
record('Y9', 'a consistent extra private record of a module Other that has no file in the module directory', 'REJECT', *run(['check', d, MODS]))
'''
t = t[:tail] + NEW_CASES + t[tail:]
left = [x for x in ('lrs', 'TopRightCell', 'lower_row', 'LowerRow', 'singlePass_support_side', 'not_connected_lower_support') if x in t]
OUT.write_text(t, encoding='utf-8')
print('written %s: %d lines | left-over old names: %s' % (OUT.name, t.count('\n'), left))
