#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): make my_checker_sample_neh.py from my sample of an earlier Lean round's checker
(review_ssc/my_checker_sample_ssc.py: two modules with one public target each, as in this round) by textual
replacements, each asserted to apply (the count is printed). Text only; runs nothing.
usage: python3 -I make_my_sample_neh.py"""
import pathlib
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
t = (SP / 'review_ssc/my_checker_sample_ssc.py').read_text(encoding='utf-8')
i = t.index('"""'); j = t.index('"""', i + 3) + 3
DOC = '''"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): my own sample of the focused driver's checker
(scripts/plateau_north_edge_history/check_outputs.py), independent of the subagent's controls. MADE BEFORE I SAW THE
DRIVER OR ANY OF ITS OUTPUTS (generated on 2026-12-10 while the subagent was still writing the two modules, before
any driver of this round existed): it is my sample of an earlier Lean round's checker (the south support side: two modules, one public target
each, as here) with names replaced by make_my_sample_neh.py. The first target is
topRight_cell_even_and_south_history_eq_north_history of the module ColumnHistory, the second
topRight_cell_visit_iff_north_history_odd_of_gap_three of the module GapThreeCriterion; the scan cases use scratch
copies of ColumnHistory.lean, X9 one of GapThreeCriterion.lean; S12 and L1 change the FIRST of the two places
`u < v`, X5 changes the `∃ z s` of the second captured statement; cases Y1-Y9 address the TWO defining
modules. Each case copies the five outputs of a genuine run into its own scratch directory, changes them, and runs the
checker (`python3 -I`), the only process this script starts. L1 runs a scratch COPY of the checker beside a changed
copy of the expected statements. Nothing in the repository is written. Each case states what a checker that
establishes the driver's claims should do (REJECT or ACCEPT) and what this one did.
usage: python3 -I my_checker_sample_neh.py <genuine output dir> <new scratch dir> <label>"""'''
t = t[:i] + DOC + t[j:]
REPS = [
    ('topRight_cell_south_support_side', 'topRight_cell_even_and_south_history_eq_north_history'),
    ('topRight_cell_shared_base_curve', 'topRight_cell_visit_iff_north_history_odd_of_gap_three'),
    ('PlateauSouthSupportSide', 'PlateauNorthEdgeHistory'),
    ('plateau_south_support_side', 'plateau_north_edge_history'),
    ('SharedBaseCurve', 'GapThreeCriterion'),
    ('SouthSide', 'ColumnHistory'),
    ('∃ y b', '∃ z s'),
    ('∀ y b', '∀ z s'),
]
for a, b in REPS:
    k = t.count(a)
    assert k >= 1, a
    print('%3d x  %s  ->  %s' % (k, a, b))
    t = t.replace(a, b)
out = SP / 'review_neh/my_checker_sample_neh.py'
assert not out.exists()
out.write_text(t, encoding='utf-8')
print('written: %d lines' % t.count('\n'))
