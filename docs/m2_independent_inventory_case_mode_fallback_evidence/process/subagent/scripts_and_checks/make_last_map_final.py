"""make_last_map_final.py -- Phase 5 step 3: the final placement map. Reads the Phase 4 map A/last_map_p4.tsv (kept as
it is), keeps every one of its rows except the report file's, which now comes from the third version, adds the rows of
what Phase 4 left unmapped and of what Phase 5 adds, and writes A/last_map.tsv (<repository-relative destination><TAB>
<source path relative to SP>) and A/last_map_pending_final.txt (what exists only at the placement), both with mode
'x'. Some sources are written after this script runs (the third version's count of record and diff of record, the
record of changes, the check of the third version, the reading of the session's texts with its check); the checker
check_last_map_final.py runs after all of them exist. NOT added (development material): main_text_v3_count_dev1-3.txt
and main_text_v2_to_v3_diff_dev3.txt. Places nothing. ASCII. Usage: python3 -I make_last_map_final.py"""
import os

SP = os.path.dirname(os.path.dirname(os.path.realpath(os.path.abspath(__file__))))
EV = 'docs/m2_independent_inventory_case_mode_fallback_evidence'
REPORT = 'docs/m2_independent_inventory_case_mode_fallback_report.md'
PR = f'{EV}/process'
P = f'{EV}/process/subagent'
T = f'{EV}/process/text_versions'
S = f'{P}/scripts_and_checks'
rows = [tuple(l.split(chr(9))) for l in open(os.path.join(SP, 'iif', 'last_map_p4.tsv'), encoding='utf-8').read().split(chr(10)) if l]
n4 = len(rows)
old_report = [r for r in rows if r[0] == REPORT]
assert old_report == [(REPORT, 'iif/main_text_v2.md')], old_report
rows = [(REPORT, 'iif/main_text_v3.md') if r[0] == REPORT else r for r in rows]
add = [
    # left unmapped in Phase 4
    (f'{P}/last_map_p4.tsv', 'iif/last_map_p4.tsv'),
    (f'{P}/last_map_p4_pending.txt', 'iif/last_map_p4_pending.txt'),
    (f'{S}/last_map_p4_check_output.txt', 'iif/last_map_p4_check_output.txt'),
    (f'{S}/make_check_p4b.py', 'iif/make_check_p4b.py'),
    (f'{S}/check_last_map_p4b.py', 'iif/check_last_map_p4b.py'),
    (f'{S}/last_map_p4b_check_output.txt', 'iif/last_map_p4b_check_output.txt'),
    (f'{P}/handbacks/handback4_final.txt', 'iif/handback4_final.txt'),
    (f'{P}/logs/clock_r4.txt', 'iif/clock_r4.txt'),
    (f'{P}/logs/conduct_r4.txt', 'iif/conduct_r4.txt'),
    (f'{P}/logs/failures_r4.txt', 'iif/failures_r4.txt'),
    (f'{P}/logs/steps_log_r4.txt', 'iif/steps_log_r4.txt'),
    (f'{P}/state/status_r4_step3.txt', 'iif/status_r4_step3.txt'),
    # Phase 5: the third version and its record
    (f'{T}/main_text_v3.md', 'iif/main_text_v3.md'),
    (f'{T}/main_text_v3_counts.txt', 'iif/main_text_v3_counts.txt'),
    (f'{T}/main_text_v2_to_v3_diff.txt', 'iif/main_text_v2_to_v3_diff.txt'),
    (f'{T}/changes_main_v2_to_v3.txt', 'iif/changes_main_v2_to_v3.txt'),
    (f'{T}/count_words_r5.py', 'iif/count_words_r5.py'),
    (f'{S}/main_text_v3_check.py', 'iif/main_text_v3_check.py'),
    (f'{S}/main_text_v3_check_output.txt', 'iif/main_text_v3_check_output.txt'),
    # Phase 5: state captures
    (f'{P}/state/status_r5_step0.txt', 'iif/status_r5_step0.txt'),
    (f'{P}/state/tree_state_r5.txt', 'iif/tree_state_r5.txt'),
    # Phase 5: the first reading of the session's two texts, with its check
    (f'{PR}/review_of_session_texts_pass1.txt', 'iif/review_of_session_texts_pass1.txt'),
    (f'{PR}/review_of_session_texts_pass1_check.py', 'iif/review_of_session_texts_pass1_check.py'),
    (f'{PR}/review_of_session_texts_pass1_check_output.txt', 'iif/review_of_session_texts_pass1_check_output.txt'),
    # Phase 5: this map, its pending list and the scripts that make and check it
    (f'{P}/last_map.tsv', 'iif/last_map.tsv'),
    (f'{P}/last_map_pending_final.txt', 'iif/last_map_pending_final.txt'),
    (f'{S}/make_last_map_final.py', 'iif/make_last_map_final.py'),
    (f'{S}/make_check_final.py', 'iif/make_check_final.py'),
    (f'{S}/check_last_map_final.py', 'iif/check_last_map_final.py'),
]
rows += add
PENDING = [
    f'{P}/logs/clock_r5.txt, conduct_r5.txt, failures_r5.txt, steps_log_r5.txt  -- the Phase 5 logs (and those of '
    'later phases), as snapshots at the placement',
    f'{P}/state/  -- the state capture of Phase 5 step 4 (A/status_r5_step4.txt) and later ones',
    f'{P}/handbacks/  -- Hand-back 5 and later',
    f'{S}/last_map_final_check_output.txt  -- the output of the check of this map (written after this map)',
    f'{PR}/  -- my later readings and checks of the session\'s texts (the second versions; the built texts)',
    f'{PR}/failures_and_reruns.txt and its generator  -- when the milestone\'s failure lists are final',
    f'{T}/  -- a later version of the report only if the session asks for one, with its count of record and diff',
    f'{PR}/inventory.txt  -- LAST, the inventory of every file of the evidence folder but itself',
]
with open(os.path.join(SP, 'iif', 'last_map.tsv'), 'x', encoding='utf-8') as f:
    for d, s in rows:
        f.write(f'{d}\t{s}\n')
with open(os.path.join(SP, 'iif', 'last_map_pending_final.txt'), 'x', encoding='utf-8') as f:
    f.write('last_map_pending_final.txt -- what will be placed from my tree but exists only at the placement (one item '
            'per line)\n')
    for p in PENDING:
        f.write(p + '\n')
print(f'kept {n4} rows of the Phase 4 map (the report row now from v3), added {len(add)}: {len(rows)} rows in '
      f'last_map.tsv; {len(PENDING)} pending items')
