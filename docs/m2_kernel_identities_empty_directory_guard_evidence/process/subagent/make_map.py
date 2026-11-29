"""make_map.py -- writes the DRAFT placement map of the subagent's files for this milestone (Phase 2 step 6, kie):
A/last_map_draft.tsv (<repository-relative destination><TAB><source path relative to SP>, every file that exists now)
and A/last_map_pending.txt (destinations of files that exist only later, each with a note). It enumerates the sources
from the scratch layout by fixed names and by listing the logs folders; it copies nothing and changes nothing else.
Both outputs are opened with mode 'x'. Then run check_map.py. ASCII.
Usage: python3 -I make_map.py SNAPSHOT_SUFFIX     (the suffix of the log snapshots under A/snapshots/, e.g. 20261129T0100Z)"""
import glob, os, sys

SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
A = SP + '/kie'
EVR = 'docs/m2_kernel_identities_empty_directory_guard_evidence'
REPORT = 'docs/m2_kernel_identities_empty_directory_guard_' + 're' + 'port.md'
snap = sys.argv[1]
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


# the report and the top of the evidence folder
add(REPORT, 'kie/main_text_v1.md')
add(f'{EVR}/verify_parity_output.txt', 'kie/production_run_output.txt')
add(f'{EVR}/verifier_diff.txt', 'kie/verifier_diff_v2.txt')
add(f'{EVR}/kernelaudit_diff.txt', 'kie/kernelaudit_diff_v2.txt')
add(f'{EVR}/after_run_checks.py', 'kie/after_run_checks.py')
add(f'{EVR}/after_run_checks_output.txt', 'kie/after_run_checks_output.txt')
# regression/: the final forms and the runs of record on v2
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
# regression/first_version/: the first forms and the Phase 1 runs on v1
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
# process/subagent/
P = f'{EVR}/process/subagent'
for s in ('clock.txt', 'steps_log.txt', 'failures.txt', 'conduct.txt'):
    add(f'{P}/{s}', f'kie/snapshots/{s[:-4]}_{snap}.txt')
for s in ('spec_check.txt', 'spec_check_v2.txt', 'departures.txt', 'make_repaired_v1.py', 'make_repaired_v2.py',
          'make_repaired_v2_output.txt', 'check_v2_diffs.py', 'check_v2_diffs_output.txt', 'verifier_diff_v1.txt',
          'kernelaudit_diff_v1.txt', 'verifier_diff_v2.txt', 'kernelaudit_diff_v2.txt', 'verifier_diff_v1_to_v2.txt',
          'kernelaudit_diff_v1_to_v2.txt', 'preflight_step0.txt', 'state_check_step7.txt', 'state_check_step7_tracked.txt',
          'phase2_preflight_step0.txt', 'phase2_placement_check.txt', 'phase2_state_check.txt', 'make_map.py',
          'check_map.py', 'production_run_start.txt', 'production_run_exit.txt', 'after_run_shasum_check.txt',
          'README_regression_wordcount.txt'):
    add(f'{P}/{s}', f'kie/{s}')
for v in ('v1', 'v2'):
    add(f'{P}/verify_parity_repaired_{v}.sh.txt', f'kie/verify_parity_repaired_{v}.sh')
    add(f'{P}/KernelAudit_repaired_{v}.lean.txt', f'kie/KernelAudit_repaired_{v}.lean')
# process/text_versions/
T = f'{EVR}/process/text_versions'
add(f'{T}/main_text_v1.md', 'kie/main_text_v1.md')
add(f'{T}/main_text_v1_wordcount.txt', 'kie/main_text_v1_wordcount.txt')
add(f'{T}/main_text_v1_chars.txt', 'kie/main_text_v1_chars.txt')
# the earlier states: trial 1 (over the limit) kept as a file; trial 2 was rewritten (a text under development), only
# its counts remain; trial 3 is the final text
add(f'{T}/main_text_v1_trial1_overlength.md', 'kie/main_text_v1_trial1_overlength.md')
for t in ('trial1', 'trial2', 'trial3'):
    add(f'{T}/main_text_v1_wordcount_{t}.txt', f'kie/main_text_v1_wordcount_{t}.txt')
    add(f'{T}/main_text_v1_chars_{t}.txt', f'kie/main_text_v1_chars_{t}.txt')
add(f'{T}/count_words.py', 'kie/count_words.py')
add(f'{T}/char_inventory.py', 'kie/char_inventory.py')
# NOT placed: ps_snapshot_step7.txt (the whole process table of the machine, other programs' command lines included);
# the console copies r2_evidence_console.txt, guard_*_r2_console.txt, compare_r1_r2_console.txt and
# guard_summary_r2_console.txt (console copies of invocations whose own logs and outputs are placed; not compared)
# process/
add(f'{EVR}/process/readings_of_session_texts.txt', 'kie/readings_of_session_texts.txt')
add(f'{EVR}/process/failures_and_reruns.txt', 'kie/failures_and_reruns.txt')
add(f'{EVR}/process/make_failures_and_reruns.py', 'kie/make_failures_and_reruns.py')
with open(os.path.join(A, 'last_map_draft.tsv'), 'x', encoding='utf-8') as f:
    f.writelines(f'{d}\t{s}\n' for d, s in rows)
pending = [(f'{EVR}/process/subagent/last_map_draft.tsv', 'this map itself, as finally checked'),
           (f'{EVR}/process/subagent/last_map_pending.txt', 'this list itself'),
           (f'{EVR}/process/subagent/check_map_output.txt', 'the output of check_map.py, written after this map'),
           (f'{EVR}/process/inventory.txt', 'LAST: the inventory of every placed file with its sha256, made at placement')]
with open(os.path.join(A, 'last_map_pending.txt'), 'x', encoding='utf-8') as f:
    f.writelines(f'{d}\t{n}\n' for d, n in pending)
print(f'map rows: {len(rows)}; pending: {len(pending)}')
