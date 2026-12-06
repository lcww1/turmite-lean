#!/usr/bin/env python3
"""Orchestrator (lrs, lower-row separation): make this round's nanoda driver from the previous theorem milestone's
(the top-right footprint cell and first contact; SP/review_trf/nanoda_scripts), by exact textual replacements, each of
which must apply the stated number of times. Writes SP/review_lrs/nanoda_scripts (must not exist). Runs nothing.
usage: python3 -I adapt_nanoda_scripts_lrs.py"""
import pathlib

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC = SP / 'review_trf/nanoda_scripts'
DST = SP / 'review_lrs/nanoda_scripts'
assert SRC.is_dir() and not DST.exists()
DST.mkdir()


def patch(name, renames, reps):
    t = (SRC / name).read_text(encoding='utf-8')
    assert t.count('PlateauTopRightCell') == renames, (name, t.count('PlateauTopRightCell'), renames)
    t = t.replace('PlateauTopRightCell', 'PlateauLowerRowSeparation')
    for old, new, count in reps:
        assert t.count(old) == count, (name, old[:60], t.count(old), count)
        t = t.replace(old, new)
    for bad in ('trf', 'TopRightCell', 'top-right footprint', 'topRight_cell_ne_first_contact'):
        assert bad not in t, (name, bad)
    (DST / name).write_text(t, encoding='utf-8')
    print('%-28s module-name renames %d; other replacements %d' % (name, renames, len(reps)))


patch('common.py', 2, [
    ('(the top-right footprint cell and first contact; adapted from the plateau mask-arcs driver)',
     '(lower-row separation; adapted from the top-right-cell driver)', 1),
    ("W = SP / 'trf_nanoda'", "W = SP / 'lrs_nanoda'", 1),
    ("PRINCIPAL = ['TurmiteLean.Highways.PlateauLowerRowSeparation.' + x for x in (\n"
     "    'topRight_cell_ne_first_contact',)]\n",
     "PRINCIPAL = ['TurmiteLean.Highways.PlateauLowerRowSeparation.' + x for x in (\n"
     "    'topRight_cell_not_connected_lower_support', 'singlePass_support_side')]\n", 1),
])
patch('s01_snapshot.py', 4, [])
for name in ('s02_build.py', 's03_inventory_select.py', 's04_export_check.py', 's05_index.py', 's06_readback_controls.py',
             's07_mutation_control.py', 'DefiningModules.lean'):
    patch(name, 0, [])
patch('s08_defining_modules.py', 2, [])
patch('Inventory.lean', 3, [])
print(sorted(p.name for p in DST.iterdir()))
