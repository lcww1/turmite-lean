#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): make this round's nanoda driver
from the previous theorem milestone's (the all-gap visit criterion; SP/review_agv/nanoda_scripts_final), by exact
textual replacements, each of which must apply the stated number of times. One class of defining modules is added
(the previous milestone's two modules), so that records they define are counted by name and not as "other modules
of this project". Writes SP/review_neh/<destination> (must not exist). Runs nothing.
usage: python3 -I adapt_nanoda_scripts_neh.py dev|final|record
       dev   -> SP/review_neh/nanoda_scripts        with the workspace SP/neh_nanoda        (a development run)
       final -> SP/review_neh/nanoda_scripts_final  with the workspace SP/neh_nanoda_final  (the run on the Phase 1
                sources, 2026-12-10 23:02:53 GMT; superseded once the documentation edits of Phase 1b were made)
       record -> SP/review_neh/nanoda_scripts_record with the workspace SP/neh_nanoda_record (the run of record, on
                the final sources)"""
import pathlib, sys

mode = sys.argv[1]
assert mode in ('dev', 'final', 'record')
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC = SP / 'review_agv/nanoda_scripts_final'
DST = SP / 'review_neh' / {'dev': 'nanoda_scripts', 'final': 'nanoda_scripts_final', 'record': 'nanoda_scripts_record'}[mode]
WNAME = {'dev': 'neh_nanoda', 'final': 'neh_nanoda_final', 'record': 'neh_nanoda_record'}[mode]
assert SRC.is_dir() and not DST.exists()
DST.mkdir()
OLD, NEW = 'PlateauAllGapSharing', 'PlateauNorthEdgeHistory'
AGS = "'TurmiteLean.Highways.' + 'Plateau' + 'AllGap' + 'Sharing.' + x for x in ('VisitCriterion', 'NextLapSharing')"


def patch(name, renames, reps):
    t = (SRC / name).read_text(encoding='utf-8')
    assert t.count(OLD) == renames, (name, t.count(OLD), renames)
    t = t.replace(OLD, NEW)
    for old, new, count in reps:
        assert t.count(old) == count, (name, old[:60], t.count(old), count)
        t = t.replace(old, new)
    for bad in ('agv', 'topRight_cell_shares_iff_visit', 'topRight_cell_shares_of_onGamma_succ', OLD):
        assert bad not in t, (name, bad)
    (DST / name).write_text(t, encoding='utf-8')
    print('%-28s module-name renames %d; other replacements %d' % (name, renames, len(reps)))


patch('common.py', 2, [
    ('(the all-gap visit criterion and public next-lap sharing; adapted from the first-contact-visit-count driver)',
     '(the north-edge history criterion at the shortest strict gap; adapted from the all-gap-sharing driver)', 1),
    ("W = SP / 'agv_nanoda_final'                # the audit's own fresh workspace (the run on the final bytes)",
     "W = SP / '%s'                # the audit's own fresh workspace (%s)" % (
         WNAME, 'a development run' if mode == 'dev' else 'the run on the final bytes'), 1),
    ("    'topRight_cell_shares_iff_visit', 'topRight_cell_shares_of_onGamma_succ')]\n",
     "    'topRight_cell_even_and_south_history_eq_north_history',\n"
     "    'topRight_cell_visit_iff_north_history_odd_of_gap_three')]\n", 1),
    ("FCVISIT = {", "ALLGAP = {" + AGS + "}\nFCVISIT = {", 1),
])
patch('s01_snapshot.py', 4, [
    ("print('plateau first-contact-visit-count modules in the closure: %d' % len(FCVISIT & set(graph)))\n",
     "print('plateau all-gap-sharing modules in the closure: %d' % len(ALLGAP & set(graph)))\n"
     "print('plateau first-contact-visit-count modules in the closure: %d' % len(FCVISIT & set(graph)))\n", 1),
])
for name in ('s02_build.py', 's03_inventory_select.py', 's04_export_check.py', 's05_index.py', 's06_readback_controls.py',
             's07_mutation_control.py', 'DefiningModules.lean'):
    patch(name, 0, [])
patch('s08_defining_modules.py', 2, [
    ("one of the two plateau first-contact-visit-count modules /\n",
     "one of the two plateau all-gap-sharing modules /\n"
     "one of the two plateau first-contact-visit-count modules /\n", 1),
    ("    elif m in FCVISIT:\n        c = 'plateau first-contact-visit-count modules'\n",
     "    elif m in ALLGAP:\n        c = 'plateau all-gap-sharing modules'\n"
     "    elif m in FCVISIT:\n        c = 'plateau first-contact-visit-count modules'\n", 1),
    ("print('records per plateau first-contact-visit-count module:'",
     "print('records per plateau all-gap-sharing module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(ALLGAP) if bymod[m]})\n"
     "print('records per plateau first-contact-visit-count module:'", 1),
])
patch('Inventory.lean', 3, [])
print(mode, '->', DST.name, '| workspace', WNAME, '|', sorted(p.name for p in DST.iterdir()))
