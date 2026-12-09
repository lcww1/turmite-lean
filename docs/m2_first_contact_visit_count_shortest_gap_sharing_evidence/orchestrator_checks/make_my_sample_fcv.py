#!/usr/bin/env python3
"""Orchestrator (fcv): make my_checker_sample_fcv.py from my sample of the previous Lean round's checker
(review_ssc/my_checker_sample_ssc.py) by textual replacements, each asserted to apply (the count is printed).
Text only; runs nothing. usage: python3 -I make_my_sample_fcv.py"""
import pathlib
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
t = (SP / 'review_ssc/my_checker_sample_ssc.py').read_text(encoding='utf-8')
i = t.index('"""'); j = t.index('"""', i + 3) + 3
DOC = '''"""Orchestrator (fcv, first-contact visit counts and sharing at v = u + rho + 3): my own sample of the focused
driver's checker (scripts/plateau_first_contact_visit_count/check_outputs.py), independent of the subagent's controls.
MADE BEFORE I SAW THE DRIVER OR ANY OF ITS OUTPUTS (on 2026-12-09, after the Phase 2 brief was sent and while the
subagent was writing the driver): it is my sample of the previous Lean round's checker with names replaced by
make_my_sample_fcv.py. The "first target" is firstContact_later_visits_pos of the module VisitCount (the first of the
EIGHT targets); the "sixth target" is topRight_cell_shares_iff_onGamma_succ of the module ShortestGap (the first of that
module's three; it stands where the previous round's sample had its second target). In the cases that cut the
captured signatures in two (split_blocks), the "first part" is the five blocks of the module VisitCount and the
"second part" the three blocks of the module ShortestGap, so a case that doubles or swaps the parts changes the number
or the order of the eight blocks. S12 and L1 change the FIRST of the eight places `u < v`; X5 changes the first
`∃ y b` of the second part. Each case copies the five outputs of a genuine run into its own scratch directory,
changes them, and runs the checker (`python3 -I`), the only process this script starts. L1 runs a scratch COPY of the
checker beside a changed copy of the expected statements. Nothing in the repository is written. Each case states what
a checker that establishes the driver's claims should do (REJECT or ACCEPT) and what this one did.
usage: python3 -I my_checker_sample_fcv.py <genuine output dir> <new scratch dir> <label>"""'''
t = t[:i] + DOC + t[j:]
REPS = [
    ('topRight_cell_south_support_side', 'firstContact_later_visits_pos'),
    ('topRight_cell_shared_base_curve', 'topRight_cell_shares_iff_onGamma_succ'),
    ('PlateauSouthSupportSide', 'PlateauFirstContactVisitCount'),
    ('plateau_south_support_side', 'plateau_first_contact_visit_count'),
    ('SharedBaseCurve', 'ShortestGap'),
    ('SouthSide', 'VisitCount'),
    ("assert s.count('u < v') == 2", "assert s.count('u < v') == 8"),
    ("assert b2.count('∃ y b') == 1\nopen(p, 'w', encoding='utf-8').write(b1 + b2.replace('∃ y b', '∀ y b'))",
     "assert b2.count('∃ y b') == 2\nopen(p, 'w', encoding='utf-8').write(b1 + b2.replace('∃ y b', '∀ y b', 1))"),
    ('SECOND', 'SIXTH'),
]
for a, b in REPS:
    k = t.count(a)
    assert k >= 1, a
    print('%3d x  %s  ->  %s' % (k, a[:60].replace('\n', ' / '), b[:60].replace('\n', ' / ')))
    t = t.replace(a, b)
out = SP / 'review_fcv/my_checker_sample_fcv.py'
assert not out.exists()
out.write_text(t, encoding='utf-8')
print('written: %d lines' % t.count('\n'))
