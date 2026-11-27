#!/usr/bin/env python3
"""Orchestrator (plateau first single pass): make this round's nanoda driver from the previous Lean round's (the
plateau end strip, read from the notes' scratch archive), by exact textual replacements, each of which must apply
the stated number of times. Writes SP/review_fsp/nanoda_scripts (must not exist). Runs nothing.
usage: python3 -I adapt_nanoda_scripts.py"""
import pathlib

OLD_SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
NEW_SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
          'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
SRC = pathlib.Path('/Users/liamwelsh/.claude/projects/-Users-liamwelsh-Claude-Turmites/scratch-archive/'
                   'm2-plateau-end-strip-2026-11-26/review_pes/nanoda_scripts')
DST = pathlib.Path(NEW_SP) / 'review_fsp/nanoda_scripts'
assert SRC.is_dir() and not DST.exists()
DST.mkdir()

PRINCIPAL_NEW = ("PRINCIPAL = ['TurmiteLean.Highways.PlateauFirstContact.' + x for x in (\n"
                 "    'lapSymbols_toggleOn_iff', 'rotorOf_lapSymbols_toggleOn_ne_iff', 'no_double_pass_of_H1',\n"
                 "    'first_single_pass_shadow', 'label_shadow_upto', 'gap_bound', 'margin_bound', 'first_single_pass_contact')]\n")


def patch(name, reps, out_name=None):
    t = (SRC / name).read_text(encoding='utf-8')
    for old, new, count in reps:
        assert t.count(old) == count, (name, old[:60], t.count(old), count)
        t = t.replace(old, new)
    assert OLD_SP not in t and 'pes_nanoda' not in t, name
    (DST / (out_name or name)).write_text(t, encoding='utf-8')
    print('%-28s %d replacement(s)' % (out_name or name, len(reps)))


patch('common.py', [
    ('(plateau end strip; adapted from the plateau-reduction driver)', '(plateau first single pass; adapted from the plateau end-strip driver)', 1),
    (OLD_SP, NEW_SP, 1),
    ("W = SP / 'pes_nanoda'", "W = SP / 'fsp_nanoda'", 1),
    ("NEW_PREFIX = 'TurmiteLean.Highways.PlateauSeparation'\n", "NEW_PREFIX = 'TurmiteLean.Highways.PlateauFirstContact'\n"
     "SEPARATION = {'TurmiteLean.Highways.PlateauSeparation.' + x for x in ('Shadow', 'EndStrip', 'Infinitude')}\n", 1),
    ("PRINCIPAL = ['TurmiteLean.Highways.PlateauSeparation.' + x for x in ('visited_shadow', 'end_strip_records_ne',\n"
     "                                                                    'end_strip_isolated', 'infinitely_many_isolated_odd_returns')]\n",
     PRINCIPAL_NEW, 1),
])
patch('s01_snapshot.py', [
    ('every TurmiteLean/Highways/PlateauSeparation module', 'every TurmiteLean/Highways/PlateauFirstContact module', 1),
    ("(REPO / 'TurmiteLean/Highways/PlateauSeparation').glob('*.lean')", "(REPO / 'TurmiteLean/Highways/PlateauFirstContact').glob('*.lean')", 1),
    ("assert new, 'no PlateauSeparation modules'", "assert new, 'no PlateauFirstContact modules'", 1),
    ("(new PlateauSeparation modules %d, other modules %d)", "(new PlateauFirstContact modules %d, other modules %d)", 1),
    ("print('plateau-reduction modules in the closure: %d | growth-clock modules in the closure: %d | closed Replay modules in the closure (names only): %s' % (len(PLATEAU & set(graph)), len(GROWTH & set(graph)), sorted(closed_in_closure)))",
     "print('plateau end-strip modules in the closure: %d | plateau-reduction modules in the closure: %d | growth-clock modules in the closure: %d | closed Replay modules in the closure (names only): %s' % (len(SEPARATION & set(graph)), len(PLATEAU & set(graph)), len(GROWTH & set(graph)), sorted(closed_in_closure)))", 1),
])
patch('s02_build.py', [])
patch('s03_inventory_select.py', [])
patch('s04_export_check.py', [])
patch('s05_index.py', [])
patch('s06_readback_controls.py', [])
patch('s07_mutation_control.py', [
    ("named on the command line (one of the four principal theorems) gets its own statement expression as body.",
     "named on the command line (one of the principal theorems) gets its own statement expression as body.", 1),
])
patch('s08_defining_modules.py', [
    ("each record of the focused export is then placed as: defined by one of the new PlateauSeparation modules / by one of\nthe three plateau-reduction modules / by one of the nine growth-clock modules / by another module of this project /\nby no project module (Lean's core library).",
     "each record of the focused export is then placed as: defined by one of the new PlateauFirstContact modules / by one\nof the three plateau end-strip modules / by one of the three plateau-reduction modules / by one of the nine\ngrowth-clock modules / by another module of this project / by no project module (Lean's core library).", 1),
    ("        c = 'new PlateauSeparation modules'\n    elif m in PLATEAU:",
     "        c = 'new PlateauFirstContact modules'\n    elif m in SEPARATION:\n        c = 'plateau end-strip modules'\n    elif m in PLATEAU:", 1),
    ("print('records per plateau-reduction module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(PLATEAU) if bymod[m]})",
     "print('records per plateau-reduction module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(PLATEAU) if bymod[m]})\n"
     "print('records per plateau end-strip module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(SEPARATION) if bymod[m]})", 1),
])
patch('Inventory.lean', [
    ('one of the new `TurmiteLean.Highways.PlateauSeparation` modules', 'one of the new `TurmiteLean.Highways.PlateauFirstContact` modules', 1),
    ('(`TurmiteLean.Highways.PlateauSeparation` instead of `TurmiteLean`)', '(`TurmiteLean.Highways.PlateauFirstContact` instead of `TurmiteLean`)', 1),
    ('if (`TurmiteLean.Highways.PlateauSeparation).isPrefixOf mod then', 'if (`TurmiteLean.Highways.PlateauFirstContact).isPrefixOf mod then', 1),
])
patch('DefiningModules.lean', [])
print(sorted(p.name for p in DST.iterdir()))
