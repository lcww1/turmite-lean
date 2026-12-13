#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): make this round's nanoda driver from the previous theorem
milestone's (the north-edge history criterion; SP/review_neh/nanoda_scripts_record), by exact textual replacements,
each of which must apply the stated number of times. The repository path becomes the isolated worktree of this
commission. One class of defining modules is added (the previous milestone's two modules). Runs nothing.
usage: python3 -I adapt_nanoda_scripts_lvs.py dev|record
       dev    -> SP/review_lvs/nanoda_scripts        with the workspace SP/lvs_nanoda        (a development run)
       record -> SP/review_lvs/nanoda_scripts_record with the workspace SP/lvs_nanoda_record (the run of record, on
                 the final sources)"""
import pathlib, sys

mode = sys.argv[1]
assert mode in ('dev', 'record')
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC = SP / 'review_neh/nanoda_scripts_record'
DST = SP / 'review_lvs' / {'dev': 'nanoda_scripts', 'record': 'nanoda_scripts_record'}[mode]
WNAME = {'dev': 'lvs_nanoda', 'record': 'lvs_nanoda_record'}[mode]
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
assert SRC.is_dir() and not DST.exists()
DST.mkdir()
OLD, NEW = 'PlateauNorthEdgeHistory', 'PlateauLastVisitSupportArcs'
NEH = "'TurmiteLean.Highways.' + 'Plateau' + 'NorthEdge' + 'History.' + x for x in ('ColumnHistory', 'GapThreeCriterion')"


def patch(name, renames, reps):
    t = (SRC / name).read_text(encoding='utf-8')
    assert t.count(OLD) == renames, (name, t.count(OLD), renames)
    t = t.replace(OLD, NEW)
    for old, new, count in reps:
        assert t.count(old) == count, (name, old[:60], t.count(old), count)
        t = t.replace(old, new)
    for bad in ('neh', 'topRight_cell_even_and_south_history_eq_north_history',
                'topRight_cell_visit_iff_north_history_odd_of_gap_three', OLD, "'/Users/liamwelsh/Claude/turmite-lean'"):
        assert bad not in t, (name, bad)
    (DST / name).write_text(t, encoding='utf-8')
    print('%-28s module-name renames %d; other replacements %d' % (name, renames, len(reps)))


patch('common.py', 2, [
    ('(the north-edge history criterion at the shortest strict gap; adapted from the all-gap-sharing driver)',
     '(the last visit to the top-right cell and the exclusion of two support arcs; adapted from the north-edge-history driver)', 1),
    ("REPO = pathlib.Path('/Users/liamwelsh/Claude/turmite-lean')",
     "REPO = pathlib.Path('%s')   # the isolated worktree of this commission" % WT, 1),
    ("W = SP / 'neh_nanoda_record'                # the audit's own fresh workspace (the run on the final bytes)",
     "W = SP / '%s'                # the audit's own fresh workspace (%s)" % (
         WNAME, 'a development run' if mode == 'dev' else 'the run on the final bytes'), 1),
    ("    'topRight_cell_even_and_south_history_eq_north_history',\n"
     "    'topRight_cell_visit_iff_north_history_odd_of_gap_three')]\n",
     "    'topRight_cell_north_history_eq_natParity_last_pass',\n"
     "    'topRight_cell_last_pass_exchanged',\n"
     "    'topRight_cell_side_history_eq_natParity_last_pass',\n"
     "    'not_both_entry_sides_support_of_gap_three')]\n", 1),
    ("ALLGAP = {", "NORTHEDGE = {" + NEH + "}\nALLGAP = {", 1),
])
patch('s01_snapshot.py', 4, [
    ("print('plateau all-gap-sharing modules in the closure: %d' % len(ALLGAP & set(graph)))\n",
     "print('plateau north-edge-history modules in the closure: %d' % len(NORTHEDGE & set(graph)))\n"
     "print('plateau all-gap-sharing modules in the closure: %d' % len(ALLGAP & set(graph)))\n", 1),
])
for name in ('s02_build.py', 's03_inventory_select.py', 's04_export_check.py', 's05_index.py', 's06_readback_controls.py',
             's07_mutation_control.py', 'DefiningModules.lean'):
    patch(name, 0, [])
patch('s08_defining_modules.py', 2, [
    ("one of the two plateau all-gap-sharing modules /\n",
     "one of the two plateau north-edge-history modules /\n"
     "one of the two plateau all-gap-sharing modules /\n", 1),
    ("    elif m in ALLGAP:\n        c = 'plateau all-gap-sharing modules'\n",
     "    elif m in NORTHEDGE:\n        c = 'plateau north-edge-history modules'\n"
     "    elif m in ALLGAP:\n        c = 'plateau all-gap-sharing modules'\n", 1),
    ("print('records per plateau all-gap-sharing module:'",
     "print('records per plateau north-edge-history module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(NORTHEDGE) if bymod[m]})\n"
     "print('records per plateau all-gap-sharing module:'", 1),
])
patch('Inventory.lean', 3, [])
print(mode, '->', DST.name, '| workspace', WNAME, '|', sorted(p.name for p in DST.iterdir()))
