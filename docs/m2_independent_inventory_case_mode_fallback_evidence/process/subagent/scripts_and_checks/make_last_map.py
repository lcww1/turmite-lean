"""make_last_map.py -- Phase 3 step 4: the DRAFT of the placement map of every file that I (the subagent) will place,
and the list of what exists only later. Writes A/last_map_draft.tsv (one line per file:
<repository-relative destination><TAB><source path relative to SP>) and A/last_map_pending.txt, both with mode 'x'.
Reads only directory listings under A. Nothing is placed by this script. The plan it follows is section 4 of
brief_iif_phase3.md: the evidence folder EV = docs/m2_independent_inventory_case_mode_fallback_evidence and the report
file docs/m2_independent_inventory_case_mode_fallback_report.md. Not mapped (the plan: not placed): replicas, isolated
copies, the disk images, shims, the derived working folders and the labelled mutated and damaged copies of evidence.
ASCII. Usage: python3 -I make_last_map.py"""
import glob, os

SP = os.path.dirname(os.path.dirname(os.path.realpath(os.path.abspath(__file__))))
A = os.path.join(SP, 'iif')
EV = 'docs/m2_independent_inventory_case_mode_fallback_evidence'
REPORT = 'docs/m2_independent_inventory_case_mode_fallback_report.md'
ROWS = []


def rel(p):
    return os.path.relpath(p, SP)


def add(dest, src):
    ROWS.append((dest, rel(os.path.join(A, src)) if not os.path.isabs(src) else rel(src)))


def names(pattern):
    hits = sorted(glob.glob(os.path.join(A, pattern)))
    assert hits, pattern
    return hits


# ---- the top of EV
add(f'{EV}/verify_parity_output.txt', 'production_run_output.txt')
add(f'{EV}/verifier_diff.txt', 'verifier_diff_v2.txt')
add(f'{EV}/kernelreference_new_file_diff.txt', 'driver_newfile_diff_v2.txt')
add(f'{EV}/after_run_checks.py', 'after_run_checks.py')
add(f'{EV}/after_run_checks_output.txt', 'after_run_checks_output_2.txt')   # the second version's run (F3-1)
# ---- regression/: the final control scripts and the reproduction note
R = f'{EV}/regression'
add(f'{R}/README_regression.md', 'regression/README_regression.md')
for s in ('iif_audit_r2.py', 'iif_guard_r2.py', 'iif_guard_summary_r2.py', 'iif_records_concerned_r2.py',
          'iif_r_summary_r2.py', 'compare_r1_r2.py', 'compare_r_w2_w3.py'):
    add(f'{R}/{s}', s)
# ---- regression/audit/: the R runs of record on the final version (workdir w3)
for p in names('w3/logs/*.txt'):
    add(f'{R}/audit/logs/{os.path.basename(p)}', p)
for s in ('rec_w3_stage.txt', 'rec_w3_mutants_faulty.txt', 'rec_w3_mutants_faulty_2.txt', 'rec_w3_full.txt',
          'rec_evidence_guard_r2.txt'):
    add(f'{R}/audit/console/{s}', s)
for p in names('w3/derived/*/results.json'):
    add(f'{R}/audit/results/{os.path.basename(os.path.dirname(p))}_results.json', p)
for p in names('w3/runs/*_driver*.out'):
    add(f'{R}/audit/driver_runs/{os.path.basename(p)}', p)
for p in names('w3/runs/*_driver*.err'):
    if os.path.getsize(p):
        add(f'{R}/audit/driver_runs/{os.path.basename(p)}', p)
for p in names('w3/runs/*_full_run.out') + names('w3/runs/*_full_run.err'):
    add(f'{R}/audit/full_runs/{os.path.basename(p)}', p)
for p in names('w3/states/*.diff'):
    add(f'{R}/audit/states/{os.path.basename(p)}', p)
ra = names('w3/iso/docs/iif_r_all_*_evidence')
assert len(ra) == 1, ra
for f in ('plateau_terminal_sliding_kernel_identities.txt', 'plateau_terminal_sliding_kernel_axiom_audit.txt'):
    add(f'{R}/audit/fixture_run/LABELLED_fixture_run_{f}', os.path.join(ra[0], f))
for s in ('r_controls_summary_v2.txt', 'records_concerned_v2.txt', 'compare_r_w2_w3.txt', 'compare_r_w2_w3_note.txt'):
    add(f'{R}/audit/{s}', s)
# ---- regression/guard/: the guard runs of record on the final version (r2)
for mode in ('cs', 'ci'):
    for f in ('guard_log.txt', 'guard_results.json', 'diskutil_info.txt'):
        add(f'{R}/guard/{mode}/{f}', f'guard_{mode}_r2/out/{f}')
for s in ('guard_summary_r2.txt', 'compare_r1_r2.txt'):
    add(f'{R}/guard/{s}', s)
# ---- regression/first_version/: the runs of Phase 1 on v1
F = f'{R}/first_version'
for s in ('iif_audit.py', 'iif_guard.py', 'iif_guard_summary.py', 'iif_records_concerned.py', 'iif_r_summary.py',
          'iif_rall_recheck.py'):
    add(f'{F}/{s}', s)
for p in names('w2/logs/*.txt'):
    add(f'{F}/audit/logs/{os.path.basename(p)}', p)
for p in names('w2/derived/*/results.json'):
    add(f'{F}/audit/results/{os.path.basename(os.path.dirname(p))}_results.json', p)
for s in ('rec_w2_build.txt', 'rec_w2_prodstage.txt', 'rec_w2_stageall.txt', 'rec_w2_mutants.txt',
          'rec_w2_faultystage.txt', 'rec_w2_faultystage_2.txt', 'rec_w2_full.txt', 'rec_w2_rall_recheck.txt',
          'rec_evidence_guard.txt'):
    add(f'{F}/audit/console/{s}', s)
for s in ('r_controls_summary_v1.txt', 'records_concerned_v1.txt', 'driver_first_lines_v1.txt'):
    add(f'{F}/audit/{s}', s)
for mode in ('cs', 'ci'):
    for f in ('guard_log.txt', 'guard_results.json', 'diskutil_info.txt'):
        add(f'{F}/guard/{mode}/{f}', f'guard_{mode}_r1/out/{f}')
add(f'{F}/guard/guard_summary_v1.txt', 'guard_summary_v1.txt')
# ---- process/subagent/
P = f'{EV}/process/subagent'
for s in ('clock.txt', 'conduct.txt', 'failures.txt', 'steps_log.txt', 'clock_r2.txt', 'conduct_r2.txt',
          'failures_r2.txt', 'steps_log_r2.txt'):
    add(f'{P}/logs/{s}', s)
for s in ('spec_check.txt', 'spec_check_addendum.txt', 'spec_check_v2.txt', 'spec_check_v2_facts.txt', 'departures.txt',
          'make_repaired_v1.py', 'make_repaired_v1_output.txt', 'make_repaired_v2.py', 'make_repaired_v2_output.txt'):
    add(f'{P}/{s}', s)
for src, dest in (('verify_parity_repaired_v1.sh', 'verify_parity_repaired_v1.sh.txt'),
                  ('KernelReference_v1.lean', 'KernelReference_v1.lean.txt'),
                  ('verify_parity_repaired_v2.sh', 'verify_parity_repaired_v2.sh.txt'),
                  ('KernelReference_v2.lean', 'KernelReference_v2.lean.txt')):
    add(f'{P}/versions/{dest}', src)
for s in ('verifier_diff_v1.txt', 'driver_newfile_diff_v1.txt', 'verifier_diff_v1_to_v2.txt', 'driver_diff_v1_to_v2.txt',
          'verifier_diff_v2.txt', 'driver_newfile_diff_v2.txt'):
    add(f'{P}/versions/{s}', s)
for s in ('status_step0.txt', 'status_step6.txt', 'status_final.txt', 'status_r2_step0.txt', 'status_r2_step4.txt',
          'status_r3_step0.txt', 'status_r3_step1.txt', 'state_shasum_step6.txt', 'state_shasum_final.txt',
          'state_shasum_r2_step4.txt', 'hdiutil_info_before_guard.txt', 'hdiutil_info_step6.txt',
          'hdiutil_info_before_guard_r2.txt', 'hdiutil_info_r2_step4.txt', 'production_run_start.txt',
          'production_run_exit.txt'):
    add(f'{P}/state/{s}', s)
for s in ('handback_final_v1.txt', 'handback2_final.txt'):
    add(f'{P}/handbacks/{s}', s)
for s in ('iif_audit_r2_changes.diff', 'iif_audit_r2_changes_final.diff', 'iif_guard_r2_changes.diff',
          'iif_guard_summary_r2_changes.diff', 'iif_records_concerned_r2_changes.diff', 'iif_r_summary_r2_changes.diff',
          'iif_first_lines.py', 'either_lines_check.txt', 'check_driver_text.py', 'make_last_map.py', 'check_last_map.py'):
    add(f'{P}/scripts_and_checks/{s}', s)
# the first version of the after-run checks and its run (F3-1: its output comparison required two separate stretches)
add(f'{P}/scripts_and_checks/after_run_checks_first.py', 'after_run_checks_first.py')
add(f'{P}/scripts_and_checks/after_run_checks_output_first_run.txt', 'after_run_checks_output.txt')
PENDING = [
    f'{REPORT}  -- the report itself (drafted in the next phase)',
    f'{EV}/process/text_versions/  -- the versions of the report with hashes, word counts and checks (next phase)',
    f'{EV}/process/  -- my readings of the orchestrator\'s texts (later phase)',
    f'{EV}/process/failures_and_reruns.txt and its generator  -- written when the milestone\'s failure lists are final',
    f'{P}/logs/clock_r3.txt, conduct_r3.txt, failures_r3.txt, steps_log_r3.txt  -- Phase 3 logs, as snapshots at placement',
    f'{P}/state/  -- the state captures of Phase 3 step 5 and later',
    f'{P}/handbacks/  -- Hand-back 3 and later',
    f'{P}/scripts_and_checks/last_map_check_output.txt  -- the output of check_last_map.py (written after this map)',
    f'{P}/last_map_draft.tsv, last_map_pending.txt  -- this map itself, once final',
    f'{EV}/process/inventory  -- LAST, the inventory of everything placed',
]
with open(os.path.join(A, 'last_map_draft.tsv'), 'x', encoding='utf-8') as f:
    for d, s in ROWS:
        f.write(f'{d}\t{s}\n')
with open(os.path.join(A, 'last_map_pending.txt'), 'x', encoding='utf-8') as f:
    f.write('last_map_pending.txt -- what will be placed from my tree but exists only later (one item per line)\n')
    for p in PENDING:
        f.write(p + '\n')
print(f'wrote {len(ROWS)} rows to last_map_draft.tsv and {len(PENDING)} pending items to last_map_pending.txt')
