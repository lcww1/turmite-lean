# make_last_map_final.py -- Phase 5 second part, step 4: the subagent's FINAL map of its placement,
# A/last_map_final.tsv: one line per file, <repository-relative path><TAB><source path relative to SP>. It carries
# every line of the Phase 3 map (A/last_map.tsv, which stays as it is) with the report's source changed to the third
# version of the text, resolves the Phase 3 map's pending entries, and adds the files of Phases 4 and 5. A file that is
# generated for the tree has its own path in A (final_snapshots/, final_generated/) as its source. Written with mode
# 'x'. Usage: python3 -I make_last_map_final.py SP
import os, sys

SP = sys.argv[1]
EVP = 'docs/m2_audit_names_guard_identity_anchor_e_evidence/'
RPT = 'docs/m2_audit_names_guard_identity_anchor_e_report.md'
old = [l.split('\t') for l in open(SP + '/nfa/last_map.tsv', encoding='utf-8').read().splitlines() if l.strip()]
assert len(old) == 96 and all(len(x) == 2 for x in old), len(old)
entries = []
for path, src in old:
    if path == RPT:
        assert src == 'nfa/main_text_v2.md', src
        src = 'nfa/main_text_v3.md'
    entries.append((path, src))

added = [
    # pending in the Phase 3 map (last_map_pending_final.txt), now resolved
    ('process/subagent/clock.txt', 'nfa/final_snapshots/clock.txt'),
    ('process/subagent/conduct.txt', 'nfa/final_snapshots/conduct.txt'),
    ('process/subagent/failures.txt', 'nfa/final_snapshots/failures.txt'),
    ('process/subagent/steps_log.txt', 'nfa/final_snapshots/steps_log.txt'),
    ('process/subagent/last_map_check_output.txt', 'nfa/last_map_check_final_output.txt'),
    ('process/subagent/p3_step7_state_check.txt', 'nfa/p3_step7_state_check.txt'),
    ('process/failures_and_reruns.txt', 'nfa/final_generated/failures_and_reruns.txt'),
    ('process/review_of_session_texts_pass2.txt', 'nfa/review_of_session_texts_pass2.txt'),
    # the subagent's checks of the session's later versions; the second version of the generator
    ('process/check_of_session_texts_v3.txt', 'nfa/check_of_session_texts_v3.txt'),
    ('process/check_of_session_texts_v4.txt', 'nfa/check_of_session_texts_v4.txt'),
    ('process/failures_and_reruns_gen_v2.py', 'nfa/failures_and_reruns_gen_v2.py'),
    # the third version of this milestone's report and its records
    ('process/text_versions/main_text_v3.md', 'nfa/main_text_v3.md'),
    ('process/text_versions/changes_main_v2_to_v3.txt', 'nfa/changes_main_v2_to_v3.txt'),
    ('process/text_versions/main_text_v3_check.txt', 'nfa/main_text_v3_check.txt'),
    ('process/text_versions/main_text_v3_check_record.txt', 'nfa/main_text_v3_check_record.txt'),
    ('process/text_versions/make_main_text_v3.py', 'nfa/make_main_text_v3.py'),
    ('process/text_versions/amend_main_text_v3.py', 'nfa/amend_main_text_v3.py'),
    # the generator: the diff of its versions, the Phase 4 test's check, the check of the file of record
    ('process/subagent/failures_and_reruns_gen_v1_v2.diff', 'nfa/failures_and_reruns_gen_v1_v2.diff'),
    ('process/subagent/check_gen_v2.py', 'nfa/check_gen_v2.py'),
    ('process/subagent/failures_and_reruns_test_check.txt', 'nfa/failures_and_reruns_test_check.txt'),
    ('process/subagent/failures_and_reruns_check.txt', 'nfa/final_generated/failures_and_reruns_check.txt'),
    # the name checks of the session's README
    ('process/subagent/readme_names_check.py', 'nfa/readme_names_check.py'),
    ('process/subagent/readme_names_check_output.txt', 'nfa/readme_names_check_output.txt'),
    ('process/subagent/readme_names_check_v2.py', 'nfa/readme_names_check_v2.py'),
    ('process/subagent/readme_names_check_v4_output.txt', 'nfa/readme_names_check_v4_output.txt'),
    # the later state captures and the checks of the session's tree
    ('process/subagent/p4_step0_preflight.txt', 'nfa/p4_step0_preflight.txt'),
    ('process/subagent/p4_step4_state_check.txt', 'nfa/p4_step4_state_check.txt'),
    ('process/subagent/p4_step4_other_lines.txt', 'nfa/p4_step4_other_lines.txt'),
    ('process/subagent/p5_step0_preflight.txt', 'nfa/p5_step0_preflight.txt'),
    ('process/subagent/p5b_step0_preflight.txt', 'nfa/p5b_step0_preflight.txt'),
    ('process/subagent/check_stage2.py', 'nfa/check_stage2.py'),
    ('process/subagent/stage2_manifest_check_output.txt', 'nfa/stage2_manifest_check_output.txt'),
    ('process/subagent/thirteen_before_placement.sha256', 'nfa/thirteen_before_placement.sha256'),
    ('process/subagent/p5b_step3_placement_check.txt', 'nfa/p5b_step3_placement_check.txt'),
    # this final map, its check and the scripts that build and check the tree
    ('process/subagent/last_map_final.tsv', 'nfa/last_map_final.tsv'),
    ('process/subagent/make_last_map_final.py', 'nfa/make_last_map_final.py'),
    ('process/subagent/check_last_map_final.py', 'nfa/check_last_map_final.py'),
    ('process/subagent/last_map_final_check_output.txt', 'nfa/last_map_final_check_output.txt'),
    ('process/subagent/build_last_stage.py', 'nfa/build_last_stage.py'),
    ('process/subagent/check_last_stage.py', 'nfa/check_last_stage.py'),
]
entries += [(EVP + p, s) for p, s in added]
paths = [p for p, _ in entries]
assert len(set(paths)) == len(paths), 'a path twice'
with open(SP + '/nfa/last_map_final.tsv', 'x', encoding='utf-8') as f:
    for p, s in entries:
        f.write(p + '\t' + s + '\n')
print(f'last_map_final.tsv: {len(entries)} lines ({len(old)} carried from the Phase 3 map, {len(added)} added)')
