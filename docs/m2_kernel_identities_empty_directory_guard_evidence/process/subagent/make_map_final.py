"""make_map_final.py -- writes the FINAL placement map of the subagent's files for this milestone (Phase 3 step 3,
kie): A/last_map.tsv (<repository-relative destination><TAB><source path relative to SP>, every file that exists now)
and A/last_map_pending_final.txt (destinations of files that exist only at the placement, each with a note). It is
make_map.py of Phase 2 brought up to date: the report file is the second version; both versions with their records
lie under process/text_versions/; the reading of the session's texts lies in process/; this phase's files lie in
process/subagent/; the log snapshots and failures_and_reruns.txt are pending (made at the placement), so the Phase 2
snapshots are not mapped. make_map.py and its outputs (the Phase 2 draft) stay frozen as they are; the draft's three
files are mapped as such. It copies nothing and changes nothing else. Both outputs are opened with mode 'x'. Then run
check_map_final.py. ASCII.
Usage: python3 -I make_map_final.py"""
import glob, os, sys

SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
A = SP + '/kie'
EVR = 'docs/m2_kernel_identities_empty_directory_guard_evidence'
REPORT = 'docs/m2_kernel_identities_empty_directory_guard_' + 're' + 'port.md'
rows = []


def add(dest, src):
    assert os.path.isfile(os.path.join(SP, src)), src
    rows.append((dest, src))


def one(pattern):
    hits = sorted(glob.glob(os.path.join(SP, pattern)))
    assert len(hits) == 1, (pattern, hits)
    return os.path.relpath(hits[0], SP)


def folder(dest_dir, src_dir, suffix=''):
    for p in sorted(glob.glob(os.path.join(SP, src_dir, '*'))):
        if os.path.isfile(p):
            add(f'{dest_dir}/{os.path.basename(p)}{suffix}', os.path.relpath(p, SP))


# the report (its SECOND version) and the top of the evidence folder
add(REPORT, 'kie/main_text_v2.md')
add(f'{EVR}/verify_parity_output.txt', 'kie/production_run_output.txt')
add(f'{EVR}/verifier_diff.txt', 'kie/verifier_diff_v2.txt')
add(f'{EVR}/kernelaudit_diff.txt', 'kie/kernelaudit_diff_v2.txt')
add(f'{EVR}/after_run_checks.py', 'kie/after_run_checks.py')
add(f'{EVR}/after_run_checks_output.txt', 'kie/after_run_checks_output.txt')
# regression/: the final forms and the runs of record on v2 (unchanged from the draft)
R = f'{EVR}/regression'
add(f'{R}/README_regression.md', 'kie/regression/README_regression.md')
for s in ('kie_audit_r2.py', 'kie_guard_r2.py', 'kie_guard_summary_r2.py', 'kie_records_concerned_r2.py', 'compare_r1_r2.py',
          'compare_r1_r2_output.txt', 'extract_hdiutil_log.py'):
    add(f'{R}/{s}', f'kie/{s}')
folder(f'{R}/audit/logs', 'kie/r2/logs')
folder(f'{R}/audit/states', 'kie/r2/states')
folder(f'{R}/audit/blocks', 'kie/r2/blocks', suffix='.txt')
add(f'{R}/audit/iso_sources.sha256', 'kie/r2/iso_sources.sha256')
add(f'{R}/audit/evidence_results.json', one('kie/r2/derived/evidence_*/results.json'))
add(f'{R}/audit/records_concerned.txt', one('kie/r2/records_concerned_evidence_*.txt'))
add(f'{R}/audit/codec.txt', one('kie/r2/codec/codec_*.txt'))
for p in sorted(glob.glob(os.path.join(A, 'r2_full_*_*.txt'))):
    add(f'{R}/audit/full_runs/{os.path.basename(p)[len("r2_full_"):]}', os.path.relpath(p, SP))
ra = one('kie/r2/iso/docs/kie_r_all_*_evidence/plateau_terminal_sliding_kernel_identities.txt')
add(f'{R}/audit/fixture_run/LABELLED_fixture_run_plateau_terminal_sliding_kernel_identities.txt', ra)
add(f'{R}/audit/fixture_run/LABELLED_fixture_run_plateau_terminal_sliding_kernel_axiom_audit.txt',
    ra.replace('plateau_terminal_sliding_kernel_identities.txt', 'plateau_terminal_sliding_kernel_axiom_audit.txt'))
for mode in ('cs', 'ci'):
    folder(f'{R}/guard/{mode}', f'kie/guard_{mode}_r2/out')
    add(f'{R}/guard/{mode}/hdiutil_log.txt', f'kie/guard_{mode}_r2/hdiutil_log.txt')
add(f'{R}/guard/guard_summary.txt', 'kie/guard_summary_r2.txt')
# regression/first_version/: the first forms and the Phase 1 runs on v1 (unchanged from the draft)
F = f'{R}/first_version'
for s in ('kie_audit.py', 'kie_guard.py', 'kie_guard_summary.py', 'kie_records_concerned.py'):
    add(f'{F}/{s}', f'kie/{s}')
folder(f'{F}/audit/logs', 'kie/logs')
folder(f'{F}/audit/states', 'kie/states')
folder(f'{F}/audit/blocks', 'kie/blocks', suffix='.txt')
folder(f'{F}/audit/obs', 'kie/obs')
add(f'{F}/audit/iso_sources.sha256', 'kie/iso_sources.sha256')
add(f'{F}/audit/evidence_results.json', one('kie/derived/evidence_*/results.json'))
add(f'{F}/audit/records_concerned.txt', one('kie/records_concerned_evidence_*.txt'))
add(f'{F}/audit/codec.txt', one('kie/codec/codec_*.txt'))
for mode in ('cs', 'ci'):
    folder(f'{F}/guard/{mode}', f'kie/guard_{mode}_r1/out')
    add(f'{F}/guard/{mode}/hdiutil_log.txt', f'kie/guard_{mode}_r1/hdiutil_log.txt')
add(f'{F}/guard/guard_summary.txt', 'kie/guard_summary_r1.txt')
# process/subagent/ (the log snapshots are pending: made at the placement)
P = f'{EVR}/process/subagent'
for s in ('spec_check.txt', 'spec_check_v2.txt', 'departures.txt', 'make_repaired_v1.py', 'make_repaired_v2.py',
          'make_repaired_v2_output.txt', 'check_v2_diffs.py', 'check_v2_diffs_output.txt', 'verifier_diff_v1.txt',
          'kernelaudit_diff_v1.txt', 'verifier_diff_v2.txt', 'kernelaudit_diff_v2.txt', 'verifier_diff_v1_to_v2.txt',
          'kernelaudit_diff_v1_to_v2.txt', 'preflight_step0.txt', 'state_check_step7.txt', 'state_check_step7_tracked.txt',
          'phase2_preflight_step0.txt', 'phase2_placement_check.txt', 'phase2_state_check.txt', 'production_run_start.txt',
          'production_run_exit.txt', 'after_run_shasum_check.txt', 'README_regression_wordcount.txt',
          'make_map.py', 'check_map.py', 'last_map_draft.tsv', 'last_map_pending.txt', 'check_map_output.txt',
          'phase3_preflight_step0.txt', 'guard_group_counts.py', 'guard_group_counts_r2.txt',
          'make_map_final.py', 'check_map_final.py'):
    add(f'{P}/{s}', f'kie/{s}')
for v in ('v1', 'v2'):
    add(f'{P}/verify_parity_repaired_{v}.sh.txt', f'kie/verify_parity_repaired_{v}.sh')
    add(f'{P}/KernelAudit_repaired_{v}.lean.txt', f'kie/KernelAudit_repaired_{v}.lean')
# process/text_versions/: both versions of the report with their records
T = f'{EVR}/process/text_versions'
add(f'{T}/main_text_v1.md', 'kie/main_text_v1.md')
add(f'{T}/main_text_v1_wordcount.txt', 'kie/main_text_v1_wordcount.txt')
add(f'{T}/main_text_v1_chars.txt', 'kie/main_text_v1_chars.txt')
add(f'{T}/main_text_v1_trial1_overlength.md', 'kie/main_text_v1_trial1_overlength.md')
for t in ('trial1', 'trial2', 'trial3'):
    add(f'{T}/main_text_v1_wordcount_{t}.txt', f'kie/main_text_v1_wordcount_{t}.txt')
    add(f'{T}/main_text_v1_chars_{t}.txt', f'kie/main_text_v1_chars_{t}.txt')
add(f'{T}/main_text_v2.md', 'kie/main_text_v2.md')
add(f'{T}/main_text_v2_wordcount.txt', 'kie/main_text_v2_wordcount.txt')
add(f'{T}/main_text_v2_chars.txt', 'kie/main_text_v2_chars.txt')
for t in range(1, 9):
    add(f'{T}/main_text_v2_wordcount_trial{t}.txt', f'kie/main_text_v2_wordcount_trial{t}.txt')
for t in (2, 6):
    add(f'{T}/main_text_v2_chars_trial{t}.txt', f'kie/main_text_v2_chars_trial{t}.txt')
add(f'{T}/changes_main_v1_to_v2.txt', 'kie/changes_main_v1_to_v2.txt')
add(f'{T}/main_text_diff_v1_to_v2.txt', 'kie/main_text_diff_v1_to_v2.txt')
add(f'{T}/count_words.py', 'kie/count_words.py')
add(f'{T}/count_words_v2.py', 'kie/count_words_v2.py')
add(f'{T}/count_words_v2_on_v1_check.txt', 'kie/count_words_v2_on_v1_check.txt')
add(f'{T}/char_inventory.py', 'kie/char_inventory.py')
# process/: the subagent's readings and its failure list's generator
add(f'{EVR}/process/readings_of_session_texts.txt', 'kie/readings_of_session_texts.txt')
add(f'{EVR}/process/review_of_session_texts_pass1.txt', 'kie/review_of_session_texts_pass1.txt')
add(f'{EVR}/process/make_failures_and_reruns.py', 'kie/make_failures_and_reruns.py')
# NOT placed: ps_snapshot_step7.txt (the machine's whole process table); the console copies; the Phase 2 log snapshots
# (superseded by the snapshots made at the placement); the Phase 2 failures_and_reruns.txt (regenerated then)
with open(os.path.join(A, 'last_map.tsv'), 'x', encoding='utf-8') as f:
    f.writelines(f'{d}\t{s}\n' for d, s in rows)
pending = [(f'{P}/{s}.txt', f'snapshot of A/{s}.txt made at the placement') for s in ('clock', 'steps_log', 'failures', 'conduct')]
pending += [(f'{EVR}/process/failures_and_reruns.txt', 'regenerated by make_failures_and_reruns.py at the placement'),
            (f'{P}/phase3_state_check.txt', 'written at Phase 3 step 4, after this map'),
            (f'{P}/last_map.tsv', 'this map itself, as finally checked'),
            (f'{P}/last_map_pending_final.txt', 'this list itself'),
            (f'{P}/check_map_final_output.txt', 'the output of check_map_final.py, written after this map'),
            (f'{EVR}/process/review_of_session_texts_pass2.txt', 'a later reading of the session\'s texts, if one is made'),
            (f'{EVR}/process/inventory.txt', 'LAST: every placed file of this folder except itself, with sha256 and size')]
with open(os.path.join(A, 'last_map_pending_final.txt'), 'x', encoding='utf-8') as f:
    f.writelines(f'{d}\t{n}\n' for d, n in pending)
print(f'map rows: {len(rows)}; pending: {len(pending)}')
