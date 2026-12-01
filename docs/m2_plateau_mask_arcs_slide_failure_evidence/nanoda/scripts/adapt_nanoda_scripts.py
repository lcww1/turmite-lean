#!/usr/bin/env python3
"""Orchestrator (plateau mask arcs and slide failure): make this round's nanoda driver from the previous theorem
milestone's (the plateau terminal sliding; my archived copy of review_pts/nanoda_scripts), by exact textual
replacements, each of which must apply the stated number of times. Writes SP/review_psf/nanoda_scripts (must not
exist). Runs nothing.
usage: python3 -I adapt_nanoda_scripts.py"""
import pathlib

SP = pathlib.Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
                  'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
SRC = pathlib.Path('/Users/liamwelsh/.claude/projects/-Users-liamwelsh-Claude-Turmites/scratch-archive/'
                   'm2-plateau-terminal-sliding-2026-11-27/review_pts/nanoda_scripts')
DST = SP / 'review_psf/nanoda_scripts'
assert SRC.is_dir() and not DST.exists()
DST.mkdir()

PRINCIPAL_OLD = ("PRINCIPAL = ['TurmiteLean.Highways.PlateauTerminalSliding.' + x for x in (\n"
                 "    'shifted_data_iff', 'shifted_data_iff_K2', 'pi_witness', 'four_differences',\n"
                 "    'two_step_slide_iff', 'slide_package', 'terminal_alternatives', 'terminal_sliding')]\n")
PRINCIPAL_NEW = ("PRINCIPAL = ['TurmiteLean.Highways.PlateauSlideFailure.' + x for x in (\n"
                 "    'returnMask_arcs_before_firstSinglePass', 'two_step_slide_fails_iff', 'two_step_slide_fails_iff_of_lt')]\n")


def patch(name, reps):
    t = (SRC / name).read_text(encoding='utf-8')
    for old, new, count in reps:
        assert t.count(old) == count, (name, old[:60], t.count(old), count)
        t = t.replace(old, new)
    assert 'pts_nanoda' not in t and 'review_pts' not in t, name
    left = t.count('PlateauTerminalSliding')
    (DST / name).write_text(t, encoding='utf-8')
    print('%-28s %d replacement(s); remaining mentions of PlateauTerminalSliding: %d' % (name, len(reps), left))


patch('common.py', [
    ('(plateau terminal sliding; adapted from the plateau first-single-pass driver)',
     '(plateau mask arcs and slide failure; adapted from the plateau terminal-sliding driver)', 1),
    ("W = SP / 'pts_nanoda'", "W = SP / 'psf_nanoda'", 1),
    ("NEW_PREFIX = 'TurmiteLean.Highways.PlateauTerminalSliding'\n",
     "NEW_PREFIX = 'TurmiteLean.Highways.PlateauSlideFailure'\n"
     "TERMINAL = {'TurmiteLean.Highways.PlateauTerminalSliding.' + x for x in ('ShiftedData', 'Slide', 'Terminal', 'Witnesses')}\n", 1),
    (PRINCIPAL_OLD, PRINCIPAL_NEW, 1),
])
patch('s01_snapshot.py', [
    ('every TurmiteLean/Highways/PlateauTerminalSliding module', 'every TurmiteLean/Highways/PlateauSlideFailure module', 1),
    ("(REPO / 'TurmiteLean/Highways/PlateauTerminalSliding').glob('*.lean')", "(REPO / 'TurmiteLean/Highways/PlateauSlideFailure').glob('*.lean')", 1),
    ("assert new, 'no PlateauTerminalSliding modules'", "assert new, 'no PlateauSlideFailure modules'", 1),
    ("(new PlateauTerminalSliding modules %d, other modules %d)", "(new PlateauSlideFailure modules %d, other modules %d)", 1),
    ("print('plateau first-contact modules in the closure: %d | plateau end-strip modules in the closure: %d | plateau-reduction modules in the closure: %d | growth-clock modules in the closure: %d | closed Replay modules in the closure (names only): %s' % (len(CONTACT & set(graph)), len(SEPARATION & set(graph)), len(PLATEAU & set(graph)), len(GROWTH & set(graph)), sorted(closed_in_closure)))",
     "print('plateau terminal-sliding modules in the closure: %d | plateau first-contact modules in the closure: %d | plateau end-strip modules in the closure: %d | plateau-reduction modules in the closure: %d | growth-clock modules in the closure: %d | closed Replay modules in the closure (names only): %s' % (len(TERMINAL & set(graph)), len(CONTACT & set(graph)), len(SEPARATION & set(graph)), len(PLATEAU & set(graph)), len(GROWTH & set(graph)), sorted(closed_in_closure)))", 1),
])
for name in ('s02_build.py', 's03_inventory_select.py', 's04_export_check.py', 's05_index.py', 's06_readback_controls.py',
             's07_mutation_control.py', 'DefiningModules.lean'):
    patch(name, [])
patch('s08_defining_modules.py', [
    ("each record of the focused export is then placed as: defined by one of the new PlateauTerminalSliding modules / by\none of the four plateau first-contact modules /",
     "each record of the focused export is then placed as: defined by one of the new PlateauSlideFailure modules / by\none of the four plateau terminal-sliding modules / by one of the four plateau first-contact modules /", 1),
    ("        c = 'new PlateauTerminalSliding modules'\n    elif m in CONTACT:",
     "        c = 'new PlateauSlideFailure modules'\n    elif m in TERMINAL:\n        c = 'plateau terminal-sliding modules'\n    elif m in CONTACT:", 1),
    ("print('records per plateau first-contact module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(CONTACT) if bymod[m]})",
     "print('records per plateau first-contact module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(CONTACT) if bymod[m]})\n"
     "print('records per plateau terminal-sliding module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(TERMINAL) if bymod[m]})", 1),
])
patch('Inventory.lean', [
    ('one of the new `TurmiteLean.Highways.PlateauTerminalSliding` modules', 'one of the new `TurmiteLean.Highways.PlateauSlideFailure` modules', 1),
    ('(`TurmiteLean.Highways.PlateauTerminalSliding` instead of `TurmiteLean`)', '(`TurmiteLean.Highways.PlateauSlideFailure` instead of `TurmiteLean`)', 1),
    ('if (`TurmiteLean.Highways.PlateauTerminalSliding).isPrefixOf mod then', 'if (`TurmiteLean.Highways.PlateauSlideFailure).isPrefixOf mod then', 1),
])
print(sorted(p.name for p in DST.iterdir()))
