#!/usr/bin/env python3
"""Orchestrator (ssc, the south support side and the shared base curve): make this round's nanoda driver from the
previous theorem milestone's (lower-row separation; SP/review_lrs/nanoda_scripts), by exact textual replacements,
each of which must apply the stated number of times. Two classes of defining modules are added (the previous
milestone's module and the top-right-cell module), so that records they define are counted by name and not as
"other modules of this project". Writes SP/review_ssc/nanoda_scripts (must not exist). Runs nothing.
usage: python3 -I adapt_nanoda_scripts_ssc.py"""
import pathlib

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC = SP / 'review_lrs/nanoda_scripts'
DST = SP / 'review_ssc/nanoda_scripts'
assert SRC.is_dir() and not DST.exists()
DST.mkdir()


def patch(name, renames, reps):
    t = (SRC / name).read_text(encoding='utf-8')
    assert t.count('PlateauLowerRowSeparation') == renames, (name, t.count('PlateauLowerRowSeparation'), renames)
    t = t.replace('PlateauLowerRowSeparation', 'PlateauSouthSupportSide')
    for old, new, count in reps:
        assert t.count(old) == count, (name, old[:60], t.count(old), count)
        t = t.replace(old, new)
    for bad in ('lrs', 'not_connected_lower_support', 'singlePass_support_side'):
        assert bad not in t, (name, bad)
    (DST / name).write_text(t, encoding='utf-8')
    print('%-28s module-name renames %d; other replacements %d' % (name, renames, len(reps)))


patch('common.py', 2, [
    ('(lower-row separation; adapted from the top-right-cell driver)',
     '(the south support side and the shared base curve; adapted from the lower-row-separation driver)', 1),
    ("W = SP / 'lrs_nanoda'", "W = SP / 'ssc_nanoda'", 1),
    ("    'topRight_cell_not_connected_lower_support', 'singlePass_support_side')]\n",
     "    'topRight_cell_south_support_side', 'topRight_cell_shared_base_curve')]\n", 1),
    ("TERMINAL = {",
     "LOWERROW = {'TurmiteLean.Highways.' + 'Plateau' + 'LowerRowSeparation.TopRightCell'}\n"
     "TOPRIGHT = {'TurmiteLean.Highways.PlateauTopRightCell.FirstContact'}\n"
     "TERMINAL = {", 1),
])
patch('s01_snapshot.py', 4, [
    ("print('plateau terminal-sliding modules in the closure: %d | ",
     "print('plateau lower-row-separation modules in the closure: %d | plateau top-right-cell modules in the closure: %d'"
     " % (len(LOWERROW & set(graph)), len(TOPRIGHT & set(graph))))\n"
     "print('plateau terminal-sliding modules in the closure: %d | ", 1),
])
for name in ('s02_build.py', 's03_inventory_select.py', 's04_export_check.py', 's05_index.py', 's06_readback_controls.py',
             's07_mutation_control.py', 'DefiningModules.lean'):
    patch(name, 0, [])
patch('s08_defining_modules.py', 2, [
    ("one of the four plateau terminal-sliding modules /",
     "the plateau lower-row-separation module / the plateau top-right-cell module /\n"
     "one of the four plateau terminal-sliding modules /", 1),
    ("    elif m in TERMINAL:\n        c = 'plateau terminal-sliding modules'\n",
     "    elif m in LOWERROW:\n        c = 'plateau lower-row-separation module'\n"
     "    elif m in TOPRIGHT:\n        c = 'plateau top-right-cell module'\n"
     "    elif m in TERMINAL:\n        c = 'plateau terminal-sliding modules'\n", 1),
    ("print('records per plateau terminal-sliding module:'",
     "print('records per plateau lower-row-separation module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(LOWERROW) if bymod[m]})\n"
     "print('records per plateau top-right-cell module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(TOPRIGHT) if bymod[m]})\n"
     "print('records per plateau terminal-sliding module:'", 1),
])
patch('Inventory.lean', 3, [])
print(sorted(p.name for p in DST.iterdir()))
