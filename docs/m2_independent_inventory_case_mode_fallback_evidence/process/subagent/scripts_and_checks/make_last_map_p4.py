"""make_last_map_p4.py -- Phase 4 step 2: the placement-map draft brought up to date. Reads the Phase 3 draft
A/last_map_draft.tsv (kept as it is), keeps every one of its rows, adds the rows of what now exists, and writes
A/last_map_p4.tsv (<repository-relative destination><TAB><source path relative to SP>) and the new pending list
A/last_map_p4_pending.txt, both with mode 'x'. Added: the report file, from the frozen second version
A/main_text_v2.md; its version record under EV/process/text_versions/ (both versions, each with its count of record,
the diff of v1 against v2, the counting script); the Phase 3 logs, now complete; the state captures of Phase 3 step 5
and Phase 4 step 0; Hand-back 3; the Phase 3 map, its pending list and its check output, at the destinations that the
Phase 3 pending list gave; this script, its checker and the post-compaction check of the draft with its output.
Both versions of the after-run checks with their outputs are rows of the Phase 3 draft already (EV/after_run_checks.py
and EV/after_run_checks_output.txt; the first version and its output under EV/process/subagent/scripts_and_checks/).
NOT added (development material): the development counts main_text_v1_count_dev1-4.txt and
main_text_v2_count_dev1-2.txt, and main_text_v1_to_v2_diff.txt (the diff of an earlier development state of v2).
Places nothing. ASCII. Usage: python3 -I make_last_map_p4.py"""
import os

SP = os.path.dirname(os.path.dirname(os.path.realpath(os.path.abspath(__file__))))
EV = 'docs/m2_independent_inventory_case_mode_fallback_evidence'
REPORT = 'docs/m2_independent_inventory_case_mode_fallback_report.md'
P = f'{EV}/process/subagent'
T = f'{EV}/process/text_versions'
rows = [tuple(l.split(chr(9))) for l in open(os.path.join(SP, 'iif', 'last_map_draft.tsv'), encoding='utf-8').read().split(chr(10)) if l]
n3 = len(rows)
add = [
    (REPORT, 'iif/main_text_v2.md'),
    (f'{T}/main_text_v1.md', 'iif/main_text_v1.md'),
    (f'{T}/main_text_v1_counts.txt', 'iif/main_text_v1_counts.txt'),
    (f'{T}/main_text_v2.md', 'iif/main_text_v2.md'),
    (f'{T}/main_text_v2_counts.txt', 'iif/main_text_v2_counts.txt'),
    (f'{T}/main_text_v1_to_v2_diff.txt', 'iif/main_text_v1_to_v2_diff_2.txt'),
    (f'{T}/count_words_r4.py', 'iif/count_words_r4.py'),
    (f'{P}/logs/clock_r3.txt', 'iif/clock_r3.txt'),
    (f'{P}/logs/conduct_r3.txt', 'iif/conduct_r3.txt'),
    (f'{P}/logs/failures_r3.txt', 'iif/failures_r3.txt'),
    (f'{P}/logs/steps_log_r3.txt', 'iif/steps_log_r3.txt'),
    (f'{P}/state/status_r3_step5.txt', 'iif/status_r3_step5.txt'),
    (f'{P}/state/status_r4_step0.txt', 'iif/status_r4_step0.txt'),
    (f'{P}/handbacks/handback3_final.txt', 'iif/handback3_final.txt'),
    (f'{P}/last_map_draft.tsv', 'iif/last_map_draft.tsv'),
    (f'{P}/last_map_pending.txt', 'iif/last_map_pending.txt'),
    (f'{P}/scripts_and_checks/last_map_check_output.txt', 'iif/last_map_check_output.txt'),
    (f'{P}/scripts_and_checks/make_last_map_p4.py', 'iif/make_last_map_p4.py'),
    (f'{P}/scripts_and_checks/check_last_map_p4.py', 'iif/check_last_map_p4.py'),
    (f'{P}/scripts_and_checks/post_c2_check.py', 'iif/post_c2_check.py'),
    (f'{P}/scripts_and_checks/post_c2_check_output.txt', 'iif/post_c2_check_output.txt'),
]
rows += add
PENDING = [
    f'{REPORT}  -- a later version if the session asks for one after reading v2, and the final version',
    f'{T}/  -- every later version of the report with its count of record (hash, words, Summary words, checks)',
    f'{EV}/process/  -- my readings of the session\'s texts (a later phase)',
    f'{EV}/process/failures_and_reruns.txt and its generator  -- when the milestone\'s failure lists are final',
    f'{P}/logs/clock_r4.txt, conduct_r4.txt, failures_r4.txt, steps_log_r4.txt  -- the Phase 4 logs, as snapshots at '
    'placement',
    f'{P}/state/  -- the state capture of Phase 4 step 3 and later ones',
    f'{P}/handbacks/  -- Hand-back 4 and later',
    f'{P}/last_map_p4.tsv, last_map_p4_pending.txt and {P}/scripts_and_checks/last_map_p4_check_output.txt  -- this '
    'map, once final',
    f'{EV}/process/inventory  -- LAST, the inventory of everything placed',
]
with open(os.path.join(SP, 'iif', 'last_map_p4.tsv'), 'x', encoding='utf-8') as f:
    for d, s in rows:
        f.write(f'{d}\t{s}\n')
with open(os.path.join(SP, 'iif', 'last_map_p4_pending.txt'), 'x', encoding='utf-8') as f:
    f.write('last_map_p4_pending.txt -- what will be placed from my tree but exists only later (one item per line)\n')
    for p in PENDING:
        f.write(p + '\n')
print(f'kept {n3} rows of the Phase 3 draft, added {len(add)}: {len(rows)} rows in last_map_p4.tsv; '
      f'{len(PENDING)} pending items')
