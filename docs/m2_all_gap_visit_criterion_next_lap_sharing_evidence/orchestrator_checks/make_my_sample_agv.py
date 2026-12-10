#!/usr/bin/env python3
"""Orchestrator (agv): make my_checker_sample_agv.py from my sample of an earlier Lean round's checker
(review_ssc/my_checker_sample_ssc.py: two modules with one public target each, as in this round) by textual
replacements, each asserted to apply (the count is printed). Text only; runs nothing.
usage: python3 -I make_my_sample_agv.py"""
import pathlib
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
t = (SP / 'review_ssc/my_checker_sample_ssc.py').read_text(encoding='utf-8')
i = t.index('"""'); j = t.index('"""', i + 3) + 3
DOC = '''"""Orchestrator (agv, the all-gap visit criterion and next-lap sharing): my own sample of the focused driver's checker
(scripts/plateau_all_gap_sharing/check_outputs.py), independent of the subagent's controls. MADE BEFORE I SAW THE
DRIVER OR ANY OF ITS OUTPUTS (on 2026-12-09, after the Phase 2 brief was sent and while the subagent was writing the
driver): it is my sample of an earlier Lean round's checker (the south support side: two modules, one public target
each, as here) with names replaced by make_my_sample_agv.py. The first target is topRight_cell_shares_iff_visit of the
module VisitCriterion, the second topRight_cell_shares_of_onGamma_succ of the module NextLapSharing; the scan cases
use scratch copies of VisitCriterion.lean, X9 one of NextLapSharing.lean; S12 and L1 change the FIRST of the two
places `u < v`, X5 changes the `∃ y b` of the second captured statement; cases Y1-Y9 address the TWO defining
modules. Each case copies the five outputs of a genuine run into its own scratch directory, changes them, and runs the
checker (`python3 -I`), the only process this script starts. L1 runs a scratch COPY of the checker beside a changed
copy of the expected statements. Nothing in the repository is written. Each case states what a checker that
establishes the driver's claims should do (REJECT or ACCEPT) and what this one did.
usage: python3 -I my_checker_sample_agv.py <genuine output dir> <new scratch dir> <label>"""'''
t = t[:i] + DOC + t[j:]
REPS = [
    ('topRight_cell_south_support_side', 'topRight_cell_shares_iff_visit'),
    ('topRight_cell_shared_base_curve', 'topRight_cell_shares_of_onGamma_succ'),
    ('PlateauSouthSupportSide', 'PlateauAllGapSharing'),
    ('plateau_south_support_side', 'plateau_all_gap_sharing'),
    ('SharedBaseCurve', 'NextLapSharing'),
    ('SouthSide', 'VisitCriterion'),
]
for a, b in REPS:
    k = t.count(a)
    assert k >= 1, a
    print('%3d x  %s  ->  %s' % (k, a, b))
    t = t.replace(a, b)
out = SP / 'review_agv/my_checker_sample_agv.py'
assert not out.exists()
out.write_text(t, encoding='utf-8')
print('written: %d lines' % t.count('\n'))
