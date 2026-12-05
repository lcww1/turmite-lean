#!/usr/bin/env python3
"""Orchestrator (the top-right footprint cell and first contact): make this round's nanoda driver from the previous
theorem milestone's (plateau mask arcs and slide failure; my archived copy of review_psf/nanoda_scripts), by exact
textual replacements, each of which must apply the stated number of times. Writes SP/review_trf/nanoda_scripts (must
not exist). Runs nothing.
usage: python3 -I adapt_nanoda_scripts.py"""
import pathlib

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC = pathlib.Path('/Users/liamwelsh/.claude/projects/-Users-liamwelsh-Claude-Turmites/scratch-archive/'
                   'm2-plateau-mask-arcs-slide-failure-2026-12-01/review_psf/nanoda_scripts')
DST = SP / 'review_trf/nanoda_scripts'
OLD_SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
          'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
assert SRC.is_dir() and not DST.exists()
DST.mkdir()


def patch(name, renames, reps):
    t = (SRC / name).read_text(encoding='utf-8')
    assert t.count('PlateauSlideFailure') == renames, (name, t.count('PlateauSlideFailure'), renames)
    t = t.replace('PlateauSlideFailure', 'PlateauTopRightCell')
    for old, new, count in reps:
        assert t.count(old) == count, (name, old[:60], t.count(old), count)
        t = t.replace(old, new)
    for bad in ('psf', 'd6dcfc3d', 'slide failure', 'PlateauSlideFailure'):
        assert bad not in t, (name, bad)
    (DST / name).write_text(t, encoding='utf-8')
    print('%-28s module-name renames %d; other replacements %d' % (name, renames, len(reps)))


patch('common.py', 2, [
    ('(plateau mask arcs and slide failure; adapted from the plateau terminal-sliding driver)',
     '(the top-right footprint cell and first contact; adapted from the plateau mask-arcs driver)', 1),
    ("SP = pathlib.Path('" + OLD_SP + "')", "SP = pathlib.Path('" + str(SP) + "')", 1),
    ("W = SP / 'psf_nanoda'", "W = SP / 'trf_nanoda'", 1),
    ("PRINCIPAL = ['TurmiteLean.Highways.PlateauTopRightCell.' + x for x in (\n"
     "    'returnMask_arcs_before_firstSinglePass', 'two_step_slide_fails_iff', 'two_step_slide_fails_iff_of_lt')]\n",
     "PRINCIPAL = ['TurmiteLean.Highways.PlateauTopRightCell.' + x for x in (\n"
     "    'topRight_cell_ne_first_contact',)]\n", 1),
])
patch('s01_snapshot.py', 4, [])
for name in ('s02_build.py', 's03_inventory_select.py', 's04_export_check.py', 's05_index.py', 's06_readback_controls.py',
             's07_mutation_control.py', 'DefiningModules.lean'):
    patch(name, 0, [])
patch('s08_defining_modules.py', 2, [])
patch('Inventory.lean', 3, [])
print(sorted(p.name for p in DST.iterdir()))
