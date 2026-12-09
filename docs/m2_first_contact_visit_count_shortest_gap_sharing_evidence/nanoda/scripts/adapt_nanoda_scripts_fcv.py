#!/usr/bin/env python3
"""Orchestrator (fcv, first-contact visit counts and sharing at v = u + rho + 3): make this round's nanoda driver from
the previous theorem milestone's (the south support side; SP/review_ssc/nanoda_scripts), by exact textual
replacements, each of which must apply the stated number of times. One class of defining modules is added (the
previous milestone's two modules), so that records they define are counted by name and not as "other modules of
this project". Writes SP/review_fcv/nanoda_scripts (must not exist). Runs nothing.
usage: python3 -I adapt_nanoda_scripts_fcv.py"""
import pathlib

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC = SP / 'review_ssc/nanoda_scripts'
DST = SP / 'review_fcv/nanoda_scripts'
assert SRC.is_dir() and not DST.exists()
DST.mkdir()
OLD, NEW = 'PlateauSouthSupportSide', 'PlateauFirstContactVisitCount'


def patch(name, renames, reps):
    t = (SRC / name).read_text(encoding='utf-8')
    assert t.count(OLD) == renames, (name, t.count(OLD), renames)
    t = t.replace(OLD, NEW)
    for old, new, count in reps:
        assert t.count(old) == count, (name, old[:60], t.count(old), count)
        t = t.replace(old, new)
    for bad in ('ssc', 'topRight_cell_south_support_side', 'topRight_cell_shared_base_curve', OLD):
        assert bad not in t, (name, bad)
    (DST / name).write_text(t, encoding='utf-8')
    print('%-28s module-name renames %d; other replacements %d' % (name, renames, len(reps)))


patch('common.py', 2, [
    ('(the south support side and the shared base curve; adapted from the lower-row-separation driver)',
     '(first-contact visit counts and sharing at v = u + rho + 3; adapted from the south-support-side driver)', 1),
    ("W = SP / 'ssc_nanoda'", "W = SP / 'fcv_nanoda'", 1),
    ("    'topRight_cell_south_support_side', 'topRight_cell_shared_base_curve')]\n",
     "    'firstContact_later_visits_pos', 'firstContact_later_visits_mod_four',\n"
     "    'firstContact_four_le_later_visits_of_not_exchanged', 'firstContact_exchanged_of_gap_three',\n"
     "    'firstContact_later_counts_of_gap_four_of_not_exchanged', 'topRight_cell_shares_iff_onGamma_succ',\n"
     "    'topRight_cell_not_shares_iff_onGamma_succ_succ', 'topRight_cell_onGamma_succ_xor_succ_succ')]\n", 1),
    ("LOWERROW = {",
     "SOUTHSIDE = {'TurmiteLean.Highways.' + 'Plateau' + 'SouthSupport' + 'Side.' + x for x in ('SouthSide', 'SharedBaseCurve')}\n"
     "LOWERROW = {", 1),
])
patch('s01_snapshot.py', 4, [
    ("print('plateau lower-row-separation modules in the closure: %d | ",
     "print('plateau south-support-side modules in the closure: %d' % len(SOUTHSIDE & set(graph)))\n"
     "print('plateau lower-row-separation modules in the closure: %d | ", 1),
])
for name in ('s02_build.py', 's03_inventory_select.py', 's04_export_check.py', 's05_index.py', 's06_readback_controls.py',
             's07_mutation_control.py', 'DefiningModules.lean'):
    patch(name, 0, [])
patch('s08_defining_modules.py', 2, [
    ("the plateau lower-row-separation module / the plateau top-right-cell module /",
     "one of the two plateau south-support-side modules /\n"
     "the plateau lower-row-separation module / the plateau top-right-cell module /", 1),
    ("    elif m in LOWERROW:\n        c = 'plateau lower-row-separation module'\n",
     "    elif m in SOUTHSIDE:\n        c = 'plateau south-support-side modules'\n"
     "    elif m in LOWERROW:\n        c = 'plateau lower-row-separation module'\n", 1),
    ("print('records per plateau lower-row-separation module:'",
     "print('records per plateau south-support-side module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(SOUTHSIDE) if bymod[m]})\n"
     "print('records per plateau lower-row-separation module:'", 1),
])
patch('Inventory.lean', 3, [])
print(sorted(p.name for p in DST.iterdir()))
