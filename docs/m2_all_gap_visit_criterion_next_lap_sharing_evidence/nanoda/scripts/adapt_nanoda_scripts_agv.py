#!/usr/bin/env python3
"""Orchestrator (agv, the all-gap visit criterion and public next-lap sharing): make this round's nanoda driver from
the previous theorem milestone's (first-contact visit counts; SP/review_fcv/nanoda_scripts_final), by exact textual
replacements, each of which must apply the stated number of times. One class of defining modules is added (the
previous milestone's two modules), so that records they define are counted by name and not as "other modules of
this project". Writes SP/review_agv/<destination> (must not exist). Runs nothing.
usage: python3 -I adapt_nanoda_scripts_agv.py dev|final
       dev   -> SP/review_agv/nanoda_scripts        with the workspace SP/agv_nanoda        (a development run)
       final -> SP/review_agv/nanoda_scripts_final  with the workspace SP/agv_nanoda_final  (the run of record)"""
import pathlib, sys

mode = sys.argv[1]
assert mode in ('dev', 'final')
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
SRC = SP / 'review_fcv/nanoda_scripts_final'
DST = SP / 'review_agv' / ('nanoda_scripts' if mode == 'dev' else 'nanoda_scripts_final')
WNAME = 'agv_nanoda' if mode == 'dev' else 'agv_nanoda_final'
assert SRC.is_dir() and not DST.exists()
DST.mkdir()
OLD, NEW = 'PlateauFirstContactVisitCount', 'PlateauAllGapSharing'
FCV = "'TurmiteLean.Highways.' + 'Plateau' + 'FirstContact' + 'VisitCount.' + x for x in ('VisitCount', 'ShortestGap')"


def patch(name, renames, reps):
    t = (SRC / name).read_text(encoding='utf-8')
    assert t.count(OLD) == renames, (name, t.count(OLD), renames)
    t = t.replace(OLD, NEW)
    for old, new, count in reps:
        assert t.count(old) == count, (name, old[:60], t.count(old), count)
        t = t.replace(old, new)
    for bad in ('fcv', 'firstContact_', 'topRight_cell_shares_iff_onGamma', 'topRight_cell_not_shares',
                'topRight_cell_onGamma_succ_xor', OLD):
        assert bad not in t, (name, bad)
    (DST / name).write_text(t, encoding='utf-8')
    print('%-28s module-name renames %d; other replacements %d' % (name, renames, len(reps)))


patch('common.py', 2, [
    ('(first-contact visit counts and sharing at v = u + rho + 3; adapted from the south-support-side driver)',
     '(the all-gap visit criterion and public next-lap sharing; adapted from the first-contact-visit-count driver)', 1),
    ("W = SP / 'fcv_nanoda_final'                # the audit's own fresh workspace (the run on the final bytes)",
     "W = SP / '%s'                # the audit's own fresh workspace (%s)" % (
         WNAME, 'a development run' if mode == 'dev' else 'the run on the final bytes'), 1),
    ("    'firstContact_later_visits_pos', 'firstContact_later_visits_mod_four',\n"
     "    'firstContact_four_le_later_visits_of_not_exchanged', 'firstContact_exchanged_of_gap_three',\n"
     "    'firstContact_later_counts_of_gap_four_of_not_exchanged', 'topRight_cell_shares_iff_onGamma_succ',\n"
     "    'topRight_cell_not_shares_iff_onGamma_succ_succ', 'topRight_cell_onGamma_succ_xor_succ_succ')]\n",
     "    'topRight_cell_shares_iff_visit', 'topRight_cell_shares_of_onGamma_succ')]\n", 1),
    ("SOUTHSIDE = {", "FCVISIT = {" + FCV + "}\nSOUTHSIDE = {", 1),
])
patch('s01_snapshot.py', 4, [
    ("print('plateau south-support-side modules in the closure: %d' % len(SOUTHSIDE & set(graph)))\n",
     "print('plateau first-contact-visit-count modules in the closure: %d' % len(FCVISIT & set(graph)))\n"
     "print('plateau south-support-side modules in the closure: %d' % len(SOUTHSIDE & set(graph)))\n", 1),
])
for name in ('s02_build.py', 's03_inventory_select.py', 's04_export_check.py', 's05_index.py', 's06_readback_controls.py',
             's07_mutation_control.py', 'DefiningModules.lean'):
    patch(name, 0, [])
patch('s08_defining_modules.py', 2, [
    ("one of the two plateau south-support-side modules /\n",
     "one of the two plateau first-contact-visit-count modules /\n"
     "one of the two plateau south-support-side modules /\n", 1),
    ("    elif m in SOUTHSIDE:\n        c = 'plateau south-support-side modules'\n",
     "    elif m in FCVISIT:\n        c = 'plateau first-contact-visit-count modules'\n"
     "    elif m in SOUTHSIDE:\n        c = 'plateau south-support-side modules'\n", 1),
    ("print('records per plateau south-support-side module:'",
     "print('records per plateau first-contact-visit-count module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(FCVISIT) if bymod[m]})\n"
     "print('records per plateau south-support-side module:'", 1),
])
patch('Inventory.lean', 3, [])
print(mode, '->', DST.name, '| workspace', WNAME, '|', sorted(p.name for p in DST.iterdir()))
