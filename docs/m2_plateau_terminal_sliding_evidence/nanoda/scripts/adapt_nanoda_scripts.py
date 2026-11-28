#!/usr/bin/env python3
"""Orchestrator (plateau terminal sliding): make this round's nanoda driver from the previous Lean round's (the
plateau first single pass, in this session's own scratch folder review_fsp/nanoda_scripts), by exact textual
replacements, each of which must apply the stated number of times. Writes SP/review_pts/nanoda_scripts (must not
exist). Runs nothing.
usage: python3 -I adapt_nanoda_scripts.py"""
import pathlib

SP = pathlib.Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
                  'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
SRC = SP / 'review_fsp/nanoda_scripts'
DST = SP / 'review_pts/nanoda_scripts'
assert SRC.is_dir() and not DST.exists()
DST.mkdir()

PRINCIPAL_OLD = ("PRINCIPAL = ['TurmiteLean.Highways.PlateauFirstContact.' + x for x in (\n"
                 "    'lapSymbols_toggleOn_iff', 'rotorOf_lapSymbols_toggleOn_ne_iff', 'no_double_pass_of_H1',\n"
                 "    'first_single_pass_shadow', 'label_shadow_upto', 'gap_bound', 'margin_bound', 'first_single_pass_contact')]\n")
PRINCIPAL_NEW = ("PRINCIPAL = ['TurmiteLean.Highways.PlateauTerminalSliding.' + x for x in (\n"
                 "    'shifted_data_iff', 'shifted_data_iff_K2', 'pi_witness', 'four_differences',\n"
                 "    'two_step_slide_iff', 'slide_package', 'terminal_alternatives', 'terminal_sliding')]\n")


def patch(name, reps):
    t = (SRC / name).read_text(encoding='utf-8')
    for old, new, count in reps:
        assert t.count(old) == count, (name, old[:60], t.count(old), count)
        t = t.replace(old, new)
    assert 'fsp' not in t, name
    left = t.count('PlateauFirstContact')
    (DST / name).write_text(t, encoding='utf-8')
    print('%-28s %d replacement(s); remaining mentions of PlateauFirstContact: %d' % (name, len(reps), left))


patch('common.py', [
    ('(plateau first single pass; adapted from the plateau end-strip driver)',
     '(plateau terminal sliding; adapted from the plateau first-single-pass driver)', 1),
    ("W = SP / 'fsp_nanoda'", "W = SP / 'pts_nanoda'", 1),
    ("NEW_PREFIX = 'TurmiteLean.Highways.PlateauFirstContact'\n",
     "NEW_PREFIX = 'TurmiteLean.Highways.PlateauTerminalSliding'\n"
     "CONTACT = {'TurmiteLean.Highways.PlateauFirstContact.' + x for x in ('LocalLaws', 'Contact', 'StoppedShadow', 'Bounds')}\n", 1),
    (PRINCIPAL_OLD, PRINCIPAL_NEW, 1),
])
patch('s01_snapshot.py', [
    ('every TurmiteLean/Highways/PlateauFirstContact module', 'every TurmiteLean/Highways/PlateauTerminalSliding module', 1),
    ("(REPO / 'TurmiteLean/Highways/PlateauFirstContact').glob('*.lean')", "(REPO / 'TurmiteLean/Highways/PlateauTerminalSliding').glob('*.lean')", 1),
    ("assert new, 'no PlateauFirstContact modules'", "assert new, 'no PlateauTerminalSliding modules'", 1),
    ("(new PlateauFirstContact modules %d, other modules %d)", "(new PlateauTerminalSliding modules %d, other modules %d)", 1),
    ("print('plateau end-strip modules in the closure: %d | plateau-reduction modules in the closure: %d | growth-clock modules in the closure: %d | closed Replay modules in the closure (names only): %s' % (len(SEPARATION & set(graph)), len(PLATEAU & set(graph)), len(GROWTH & set(graph)), sorted(closed_in_closure)))",
     "print('plateau first-contact modules in the closure: %d | plateau end-strip modules in the closure: %d | plateau-reduction modules in the closure: %d | growth-clock modules in the closure: %d | closed Replay modules in the closure (names only): %s' % (len(CONTACT & set(graph)), len(SEPARATION & set(graph)), len(PLATEAU & set(graph)), len(GROWTH & set(graph)), sorted(closed_in_closure)))", 1),
])
for name in ('s02_build.py', 's03_inventory_select.py', 's04_export_check.py', 's05_index.py', 's06_readback_controls.py',
             's07_mutation_control.py', 'DefiningModules.lean'):
    patch(name, [])
patch('s08_defining_modules.py', [
    ("each record of the focused export is then placed as: defined by one of the new PlateauFirstContact modules / by one\nof the three plateau end-strip modules /",
     "each record of the focused export is then placed as: defined by one of the new PlateauTerminalSliding modules / by\none of the four plateau first-contact modules / by one of the three plateau end-strip modules /", 1),
    ("        c = 'new PlateauFirstContact modules'\n    elif m in SEPARATION:",
     "        c = 'new PlateauTerminalSliding modules'\n    elif m in CONTACT:\n        c = 'plateau first-contact modules'\n    elif m in SEPARATION:", 1),
    ("print('records per plateau end-strip module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(SEPARATION) if bymod[m]})",
     "print('records per plateau end-strip module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(SEPARATION) if bymod[m]})\n"
     "print('records per plateau first-contact module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(CONTACT) if bymod[m]})", 1),
])
patch('Inventory.lean', [
    ('one of the new `TurmiteLean.Highways.PlateauFirstContact` modules', 'one of the new `TurmiteLean.Highways.PlateauTerminalSliding` modules', 1),
    ('(`TurmiteLean.Highways.PlateauFirstContact` instead of `TurmiteLean`)', '(`TurmiteLean.Highways.PlateauTerminalSliding` instead of `TurmiteLean`)', 1),
    ('if (`TurmiteLean.Highways.PlateauFirstContact).isPrefixOf mod then', 'if (`TurmiteLean.Highways.PlateauTerminalSliding).isPrefixOf mod then', 1),
])
print(sorted(p.name for p in DST.iterdir()))
