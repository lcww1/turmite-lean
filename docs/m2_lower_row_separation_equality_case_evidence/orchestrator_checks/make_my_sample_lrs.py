#!/usr/bin/env python3
"""Orchestrator (lrs): make my_checker_sample_lrs.py from my sample of the previous Lean round's checker
(review_trf/my_checker_sample_trf.py): textual replacements with asserted counts for the cases carried over, then the
cases NEW in this round (the second target) appended. Text only; runs nothing.
usage: python3 -I make_my_sample_lrs.py"""
import pathlib
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC = SP / 'review_trf' / 'my_checker_sample_trf.py'
OUT = SP / 'review_lrs' / 'my_checker_sample_lrs.py'
assert not OUT.exists()
t = SRC.read_text(encoding='utf-8')
head_end = t.index('import os, shutil, subprocess, sys')
NEW_HEAD = '''#!/usr/bin/env python3
"""Orchestrator (lower-row separation and the equality case): my own sample of the focused driver's checker
(scripts/plateau_lower_row_separation/check_outputs.py), independent of the subagent's controls. WRITTEN WHILE THE
SUBAGENT WAS MAKING THE DRIVER, BEFORE I SAW IT: cases S1-S15, T1-T17, N1-N7, U1-U11, V1-V2 and L1 are those of my
sample of the previous Lean round's checker, renamed (they address the FIRST target,
topRight_cell_not_connected_lower_support); cases X1-X9 are new in this round, address the SECOND target
(singlePass_support_side) and the pair, and are named neither in my Phase 2 brief nor in the earlier sample. Each case
copies the five outputs of a genuine run into its own scratch directory, changes them, and runs the checker
(`python3 -I`), the only process this script starts. The scan cases use scratch copies of TopRightCell.lean and of the
driver's two Lean files; L1 runs a scratch COPY of the checker beside a changed copy of the expected statements.
Nothing in the repository is written. Each case states what a checker that establishes the driver's claims should do
(REJECT or ACCEPT) and what this one did.
usage: python3 -I my_checker_sample_lrs.py <genuine output dir> <new scratch dir> <label>"""
'''
t = NEW_HEAD + t[head_end:]
REPS = [
    ('scripts/plateau_top_right_cell/', 'scripts/plateau_lower_row_separation/', 2),
    ("TurmiteLean/Highways/PlateauTopRightCell'", "TurmiteLean/Highways/PlateauLowerRowSeparation'", 1),
    ('plateau_top_right_cell_kernel', 'plateau_lower_row_separation_kernel', 3),
    ('plateau_top_right_cell_theorem_statements', 'plateau_lower_row_separation_theorem_statements', 1),
    ("NS = ['TurmiteLean', 'Highways', 'PlateauTopRightCell']", "NS = ['TurmiteLean', 'Highways', 'PlateauLowerRowSeparation']", 1),
    ('turmite-lean-kernel-identities 1 plateau_top_right_cell %d', 'turmite-lean-kernel-identities 1 plateau_lower_row_separation %d', 1),
    ('turmite-lean-kernel-declarations 1 plateau_top_right_cell %d', 'turmite-lean-kernel-declarations 1 plateau_lower_row_separation %d', 1),
    ("'TurmiteLean.Highways.PlateauTopRightCell.some_other_name", "'TurmiteLean.Highways.PlateauLowerRowSeparation.some_other_name", 1),
    ('...PlateauTopRightCell.FirstContact.Sub', '...PlateauLowerRowSeparation.TopRightCell.Sub', 1),
    ("'a second PUBLIC theorem declared in the module source'", "'a third PUBLIC theorem declared in the module source'", 1),
    ("'a second public theorem whose name is the target\\'s with a prime'", None, 0),
]
for old, new, n in REPS:
    if new is None:
        continue
    assert t.count(old) == n, (old, t.count(old))
    t = t.replace(old, new)
# the remaining names, counted before replacing
for old, new in (('topRight_cell_ne_first_contact', 'topRight_cell_not_connected_lower_support'),
                 ('FirstContact', 'TopRightCell')):
    k = t.count(old)
    assert k >= 5, (old, k)
    print('replaced %d x %s' % (k, old))
    t = t.replace(old, new)
for left in ('trf', 'PlateauTopRightCell', 'plateau_top_right_cell', 'ne_first_contact', 'FirstContact'):
    assert left not in t, left
tail_start = t.index("bad = [r for r in results if not r[3]]")
NEW_CASES = r'''
# ===================== cases NEW in this round: the SECOND target and the pair (written before I saw the driver) =====================
TARGET2 = NS + ['singlePass_support_side']


def split_blocks(s):
    """The captured signatures as (block of the first target, block of the second): the second block begins at the
    line that first names the second target."""
    i = s.index('singlePass_support_side')
    start = s.rfind('\n', 0, i) + 1
    b1, b2 = s[:start], s[start:]
    assert 'topRight_cell_not_connected_lower_support' in b1 and 'topRight_cell_not_connected_lower_support' not in b2
    assert b1.endswith('\n') and b2.endswith('\n')
    return b1, b2


# X1 the second target's record and row removed consistently, the signature file untouched
d = case_dir('X1')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(recs) if r[2] == enc(TARGET2))
keep = [i for i in range(len(recs)) if i != k]
store(d, [recs[i] for i in keep], [rows[i] for i in keep])
record('X1', 'the SECOND target removed consistently from stream, table and transcript (the signature file untouched)', 'REJECT', *run(['check', d, MODS]))

# X2 the second target's signature block removed from the signatures file
d = case_dir('X2')
p = os.path.join(d, SIGS)
b1, b2 = split_blocks(open(p, encoding='utf-8').read())
open(p, 'w', encoding='utf-8').write(b1)
record('X2', "the signatures file holds the first target's block only", 'REJECT', *run(['check', d, MODS]))

# X3 the two signature blocks in the other order
d = case_dir('X3')
p = os.path.join(d, SIGS)
b1, b2 = split_blocks(open(p, encoding='utf-8').read())
open(p, 'w', encoding='utf-8').write(b2 + b1)
record('X3', 'the two signature blocks in the other order', 'REJECT', *run(['check', d, MODS]))

# X4 the second target's row given the kind def
d = case_dir('X4')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(rows) if r[4] == enc(TARGET2))
rows[k][2] = 'def'
store(d, recs, rows)
record('X4', 'the SECOND public target given the kind def', 'REJECT', *run(['check', d, MODS]))

# X5 one character of the SECOND captured statement changed (the existential made universal)
d = case_dir('X5')
p = os.path.join(d, SIGS)
b1, b2 = split_blocks(open(p, encoding='utf-8').read())
assert b2.count('∃ b') == 1
open(p, 'w', encoding='utf-8').write(b1 + b2.replace('∃ b', '∀ b'))
record('X5', 'the SECOND captured statement reads ∀ b instead of ∃ b', 'REJECT', *run(['check', d, MODS]))

# X6 the first block twice (the second target's statement replaced by a copy of the first)
d = case_dir('X6')
p = os.path.join(d, SIGS)
b1, b2 = split_blocks(open(p, encoding='utf-8').read())
open(p, 'w', encoding='utf-8').write(b1 + b1)
record('X6', "the first target's block twice, the second target's block absent", 'REJECT', *run(['check', d, MODS]))

# X7 a consistent extra PUBLIC record nested under the SECOND target with a user-style name
d = case_dir('X7')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, TARGET2 + ['extra_user'], 'TopRightCell')
store(d, recs + [rec], rows + [row])
record('X7', 'a consistent extra PUBLIC record named <second target>.extra_user', 'REJECT', *run(['check', d, MODS]))

# X8, X9 scan cases for the second target
scan_case('X8', 'theorem singlePass_support_side.user_made : True := trivial', 'a public theorem nested under the SECOND target name', 'REJECT')
dd = os.path.join(sd, 'X9')
os.makedirs(dd)
pp = os.path.join(dd, 'TopRightCell.lean')
assert src.count('singlePass_support_side') >= 2
open(pp, 'w', encoding='utf-8').write(src.replace('singlePass_support_side', 'singlePass_support_sideX'))
record('X9', 'the SECOND public theorem renamed throughout the module source (a public name that is not a target)', 'REJECT', *run(['scan', '--module', pp]))

'''
t = t[:tail_start] + NEW_CASES.lstrip('\n') + '\n' + t[tail_start:]
OUT.write_text(t, encoding='utf-8')
print('written', OUT, len(t.splitlines()), 'lines')
