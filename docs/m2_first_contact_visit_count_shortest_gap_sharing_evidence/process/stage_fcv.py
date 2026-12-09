#!/usr/bin/env python3
"""Orchestrator (fcv, first-contact visit counts and sharing at v = u + rho + 3): build the staging tree of the milestone's files
that are not yet in the repository, in scratch, and the evidence manifest.

usage: python3 -I stage_fcv.py list
       python3 -I stage_fcv.py listall      (every destination of the session's map with its source's file name)
       python3 -I stage_fcv.py write <N> <report source file> <the subagent's stage folder name: stage_<k>>

`list` prints the session's own map (destination, source), the missing sources and the naming faults, and writes
nothing. `write` creates SP/fcv_stage_<N>/place/ (which must not exist) and copies into it, at repository-relative
paths: (1) the session's files of the map below; (2) the session's staged nanoda evidence (SP/fcv_orch_evidence/nanoda);
(3) the subagent's staging tree (SP/fcv/stage_<k>/place), file by file, each file checked against the subagent's own
MANIFEST.txt (sha256 and size); (3b) the subagent's staging records (its left-out list, its notes if any, manifest
and map) under process/subagent_staging/; (4) the report. It refuses a destination that exists in the repository or
is claimed twice, a name outside [A-Za-z0-9_.-], a forbidden suffix (.lean, .olean, .ilean, .ndjson) under docs/, and
a link. Then it writes the evidence manifest MANIFEST.sha256 (one line per file: sha256, two spaces, size in bytes,
two spaces, repository-relative path) for EVERY file of the milestone except the manifest itself: the staged files
and the files already placed in the repository (the verbatim record, the two modules, the five driver files; in
this round the evidence folder itself does not exist before the placement). Copies are byte copies with mode 644. No file content is
displayed. The printed breakdown of the staged files sums to the printed total (asserted)."""
import hashlib, os, pathlib, re, shutil, sys

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
REPO = pathlib.Path('/Users/liamwelsh/Claude/turmite-lean')
R = SP / 'review_fcv'
X = SP / 'fcv_orch_stage_inputs'
EV = 'docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence/'
REPORT = 'docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md'
PLACED = ['docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md',
          'TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean',
          'TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean',
          'scripts/plateau_first_contact_visit_count/KernelAudit.lean', 'scripts/plateau_first_contact_visit_count/TheoremStatements.lean',
          'scripts/plateau_first_contact_visit_count/check_outputs.py', 'scripts/plateau_first_contact_visit_count/expected_theorem_statements.txt',
          'scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh']
BAD = ('.lean', '.olean', '.ilean', '.ndjson')

OC, PR = EV + 'orchestrator_checks/', EV + 'process/'
M = []


def add(dst, src):
    M.append((dst, pathlib.Path(src)))


# (a) the session's checks: scripts as they ran and their outputs (R = the review folder; X = files made for staging)
for name, src in (
        ('targets_fixed.lean.txt', SP / 'fcv_inputs_open/targets_fixed.lean'),
        ('targets_fixed_out.txt', SP / 'fcv_inputs_open/targets_fixed_out.txt'),
        ('make_conform_orch_fcv.py', R / 'make_conform_orch_fcv.py'), ('conform_orch.lean.txt', R / 'conform_orch.lean'),
        ('conform_orch_first_version_not_run.lean.txt', R / 'conform_orch_r0_not_run.lean'),
        ('conform_orch_as_first_run_exit_1.lean.txt', R / 'conform_orch_r1_C17_plumbing_failed.lean'),
        ('conform_orch_out_first_run_exit_1.txt', R / 'conform_orch_out_r1_C17_plumbing_failed.txt'),
        ('conform_orch_out.txt', R / 'conform_orch_out.txt'), ('conform_orch_out_final.txt', R / 'conform_orch_out_final.txt'),
        ('pp_compare_fcv.py', R / 'pp_compare_fcv.py'), ('pp_compare_output.txt', X / 'pp_compare_output.txt'),
        ('signatures_vs_targets_fcv.py', R / 'signatures_vs_targets_fcv.py'),
        ('signatures_vs_targets_output_development.txt', R / 'signatures_vs_targets_out.txt'),
        ('signatures_vs_targets_output_record.txt', R / 'signatures_vs_targets_output_record.txt'),
        ('lean_files_no_replay.txt', SP / 'fcv_inputs_open/lean_files_no_replay.txt'),
        ('driver_vs_model_fcv.py', R / 'driver_vs_model_fcv.py'), ('driver_vs_model_output.txt', R / 'driver_vs_model_out.txt'),
        ('make_my_sample_fcv.py', R / 'make_my_sample_fcv.py'), ('my_checker_sample_fcv.py', R / 'my_checker_sample_fcv.py'),
        ('my_checker_sample_fcv_as_first_run.py', R / 'my_checker_sample_fcv.py.r0_as_run_on_dev1_six_stale_labels'),
        ('my_checker_sample_output_1.txt', R / 'my_sample_dev1_out.txt'),
        ('my_checker_sample_output_2_labels_reworded.txt', R / 'my_sample_dev1_r1_out.txt'),
        ('my_checker_run_on_record_output.txt', R / 'my_checker_run_on_record_output.txt'),
        ('make_checkout_fcv.sh.txt', R / 'make_checkout_fcv.sh'), ('make_checkout_output.txt', R / 'make_checkout_out.txt'),
        ('outputs_identity_check_fcv.py', R / 'outputs_identity_check_fcv.py'),
        ('outputs_identity_check_output.txt', R / 'outputs_identity_check_output.txt'),
        ('record_run_writes_check_fcv.sh.txt', R / 'record_run_writes_check_fcv.sh'),
        ('record_run_writes_check_output_run1_checkout.txt', R / 'record_run_writes_check_output_run1_checkout.txt'),
        ('record_run_writes_check_output_run1_repository.txt', R / 'record_run_writes_check_output_run1_repository.txt'),
        ('record_run_writes_check_output_runs2to6_and_build.txt', R / 'record_run_writes_check_output_runs2to6_and_build.txt'),
        ('no_eval_check_fcv.sh.txt', R / 'no_eval_check_fcv.sh'),
        ('no_eval_check_output.txt', R / 'no_eval_check_output_after_P3.txt'),
        ('no_eval_check_before_placement_output.txt', X / 'no_eval_check_before_placement_output.txt'),
        ('olean_bytes_compare_output.txt', R / 'olean_bytes_compare_output.txt'),
        ('check_subagent_stage_fcv.py', R / 'check_subagent_stage_fcv.py'),
        ('check_subagent_stage_final_output.txt', X / 'check_subagent_stage_final_output.txt'),
        ('privacy_counts_fcv.py', R / 'privacy_counts_fcv.py'),
        ('main_text_check_fcv.py', R / 'main_text_check_fcv.py'),
        ('main_text_check_output.txt', X / 'main_text_check_output.txt'),
        ('cite_check_fcv.py', R / 'cite_check_fcv.py'),
        ('cite_check_output.txt', X / 'cite_check_output.txt'),
        ('decl_cite_check_fcv.py', R / 'decl_cite_check_fcv.py'),
        ('decl_cite_check_output.txt', X / 'decl_cite_check_output.txt'),
        ('readme_paths_check_fcv.py', R / 'readme_paths_check_fcv.py'),
        ('readme_paths_check_output.txt', X / 'readme_paths_check_output.txt'),
        ('readme_paths_check_nanoda_output.txt', X / 'readme_paths_check_nanoda_output.txt'),
        ('subagent_compaction_marks_fcv.py', R / 'subagent_compaction_marks_fcv.py'),
        ('subagent_compaction_marks_output.txt', X / 'subagent_compaction_marks_output.txt'),
        ('untracked_list_digest.txt', X / 'untracked_list_digest.txt'),
        ('subagent_process_commands_fcv.py', R / 'subagent_process_commands_fcv.py'),
        ('subagent_process_commands_output.txt', X / 'subagent_process_commands_output.txt'),
        ('runs_of_record_commands_fcv.py', R / 'runs_of_record_commands_fcv.py'),
        ('runs_of_record_commands_output.txt', X / 'runs_of_record_commands_output.txt'),
        ('my_process_commands_fcv.py', R / 'my_process_commands_fcv.py'),
        ('my_process_commands_output.txt', X / 'my_process_commands_output.txt'),
        ('check_before_final_placement_output.txt', X / 'check_before_final_placement_output.txt')):
    add(OC + name, src)
# added after the Phase 3 hand-back: checks that first ran as commands typed into a call (the command as the
# session's record holds it, and its output), tools adapted late, and the first versions of tools that were patched
for name, src in (
        ('helpers_and_conjunction_compare_command_as_run.txt', R / 'helpers_and_conjunction_compare_command_as_run.txt'),
        ('helpers_and_conjunction_compare_output.txt', R / 'helpers_and_conjunction_compare_output.txt'),
        ('inherited_first_check_command_as_run.txt', R / 'inherited_first_check_command_as_run.txt'),
        ('inherited_first_check_output.txt', R / 'inherited_first_check_output.txt'),
        ('inherited_check_fcv.py', R / 'inherited_check_fcv.py'),
        ('inherited_check_output.txt', X / 'inherited_check_output.txt'),
        ('inherited_look_rows_fcv.py', R / 'inherited_look_rows_fcv.py'),
        ('lean_files_no_replay_plus_two_new_modules.txt', R / 'lean_files_no_replay_plus_two_new_modules.txt'),
        ('subagent_controls_table_tabulate_command_as_run.txt', R / 'subagent_controls_table_tabulate_command_as_run.txt'),
        ('subagent_controls_table_tabulate_output.txt', R / 'subagent_controls_table_tabulate_output.txt'),
        ('subagent_controls_table_rules_command_as_run.txt', R / 'subagent_controls_table_rules_command_as_run.txt'),
        ('subagent_controls_table_rules_and_state_check_output.txt', R / 'subagent_controls_table_rules_and_state_check_output.txt'),
        ('extract_my_call_fcv.py', R / 'extract_my_call_fcv.py'),
        ('my_nanoda_folder_calls_fcv.py', R / 'my_nanoda_folder_calls_fcv.py'),
        ('my_nanoda_folder_calls_output.txt', X / 'my_nanoda_folder_calls_output.txt'),
        ('my_inherited_displays_fcv.py', R / 'my_inherited_displays_fcv.py'),
        ('my_inherited_displays_output.txt', X / 'my_inherited_displays_output.txt'),
        ('relative_paths_by_phase_output.txt', X / 'relative_paths_by_phase_output.txt'),
        ('my_process_commands_fcv_first_version_missed_the_second_chain.py', R / 'my_process_commands_fcv.py.r0_missed_the_second_chain_folder_name'),
        ('my_process_commands_first_output_missed_the_second_chain.txt', R / 'my_process_commands_after_P3_r0_missed_the_second_chain.txt'),
        ('check_before_launch_output.txt', X / 'check_before_launch_output.txt')):
    add(OC + name, src)
for name, src in (
        ('extract_handback_fcv_first_version_took_unstamped_records.py', R / 'extract_handback_fcv.py.r0_takes_unstamped_records'),
        ('error_results_fcv.py', R / 'error_results_fcv.py'),
        ('orchestrator_transcript_audit_phase1_first_output_before_tool_patch.txt', R / 'audits_P1_r0_before_tool_patch.txt')):
    add(PR + name, src)
for p in sorted(X.glob('check_after_phase*_output.txt')) + sorted(X.glob('check_subagent_stage_[0-9]*_output.txt')) \
        + sorted(X.glob('main_text_check_output_v*.txt')) + sorted(X.glob('cite_check_output_v*.txt')) + sorted(X.glob('decl_cite_check_output_v*.txt')) + sorted(X.glob('extra_*')):
    add(OC + p.name, p)

# (b) the process record
for name, src in (
        ('orchestrator_clock.txt', X / 'orchestrator_clock.txt'), ('clock_script.sh.txt', R / 'clock.sh'),
        ('my_failures.txt', X / 'my_failures.txt'),
        ('orchestrator_transcript_audits.txt', X / 'orchestrator_transcript_audits.txt'),
        ('messages_to_subagent.txt', X / 'messages_to_subagent.txt'),
        ('session_decisions_on_readings.txt', X / 'session_decisions_on_readings.txt'),
        ('commit_message.txt', X / 'commit_message.txt'),
        ('audit_phase.py', R / 'audit_phase.py'), ('paths_touched.py', R / 'paths_touched.py'),
        ('audit_phase_first_version_missed_commands_written_with_a_path.py', R / 'audit_phase.py.r0_misses_commands_written_with_a_path'),
        ('multi_call_messages.py', R / 'multi_call_messages.py'), ('relative_paths.py', R / 'relative_paths.py'),
        ('relative_paths_all_rows.py', R / 'relative_paths_all_rows.py'),
        ('make_audits_file.sh.txt', R / 'make_audits_file.sh'), ('calls_in_window.py', R / 'calls_in_window.py'),
        ('find_send_stamp.py', R / 'find_send_stamp.py'), ('handback_sentences.py', R / 'handback_sentences.py'),
        ('my_calls_since.py', R / 'my_calls_since.py'), ('extract_sent.py', R / 'extract_sent.py'),
        ('extract_commission_fcv.py', R / 'extract_commission_fcv.py'), ('compose_verbatim.py', R / 'compose_verbatim.py'),
        ('header_template_fcv.md', R / 'header_template_fcv.md'), ('quote_check_brief.py', R / 'quote_check_brief.py'),
        ('fill_quotes_fcv.py', R / 'fill_quotes_fcv.py'),
        # NOT staged: check.sh and baseline.sh (they hold the patterns that filter the author's untracked entries)
        ('adapt_tools_fcv.py', R / 'adapt_tools_fcv.py'),
        ('stage_fcv.py', R / 'stage_fcv.py'), ('stage_nanoda_fcv.py', R / 'stage_nanoda_fcv.py'),
        ('verify_commit_fcv.py', R / 'verify_commit_fcv.py'), ('compare_placed_fcv.py', R / 'compare_placed_fcv.py'),
        ('extract_handback_fcv.py', R / 'extract_handback_fcv.py'),
        ('make_listing_fcv.py', R / 'make_listing_fcv.py'),
        ('make_final_inputs_fcv.sh.txt', R / 'make_final_inputs_fcv.sh'),
        ('fill_readme_v1_fcv.py', R / 'fill_readme_v1_fcv.py'),
        ('patch_texts_v2_fcv.py', R / 'patch_texts_v2_fcv.py'), ('patch_texts_v3_fcv.py', R / 'patch_texts_v3_fcv.py'),
        ('briefs/brief_phase1.md', SP / 'fcv_inputs_open/brief_fcv.md'),
        ('briefs/brief_phase2.md', SP / 'fcv_inputs_phase2/brief_fcv_phase2.md'),
        ('briefs/brief_phase3.md', SP / 'fcv_inputs_phase3/brief_fcv_phase3.md'),
        ('briefs/brief_phase4.md', SP / 'fcv_inputs_phase4/brief_fcv_phase4.md'),
        ('briefs/session_figures_phase4.txt', SP / 'fcv_inputs_phase4/session_figures.txt'),
        ('briefs/my_failures_to_phase4.txt', SP / 'fcv_inputs_phase4/my_failures.txt')):
    add(PR + name, src)
# the bodies of ALL the subagent's hand-backs (taken from the session's record by script):
# subagent_handback_P<x>.txt -> process/subagent_handback_phase<x>.txt
for p in sorted(R.glob('subagent_handback_P*.txt')):
    add(PR + p.name.replace('subagent_handback_P', 'subagent_handback_phase'), p)
for d in sorted(SP.glob('fcv_inputs_phase[5-9]*')) + sorted(SP.glob('fcv_inputs_commit')):
    for p in sorted(d.iterdir()):
        if p.is_file():
            add(PR + 'briefs/' + d.name.replace('fcv_inputs_', '') + '/' + p.name, p)
add(EV + 'README.md', X / 'evidence_README.md')

NAME = re.compile(r'^[A-Za-z0-9_.-]+$')


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def faults(dst):
    out = []
    if any(not NAME.match(part) for part in dst.split('/')):
        out.append('name')
    if dst.startswith('docs/') and dst.endswith(BAD):
        out.append('suffix')
    if (REPO / dst).exists() or (REPO / dst).is_symlink():
        out.append('exists in the repository')
    return out


mode = sys.argv[1]
dsts = [d for d, s in M]
assert len(dsts) == len(set(dsts)), 'duplicate destination in the session map'
if mode == 'list':
    missing = [d for d, s in M if not s.is_file()]
    bad = [(d, faults(d)) for d, s in M if faults(d)]
    print('session map: %d destinations | sources missing: %d | naming or existence faults: %d' % (len(M), len(missing), len(bad)))
    for d in missing:
        print('   MISSING SOURCE for', d[len(EV):])
    for d, f in bad:
        print('   FAULT', f, d)
    sys.exit(0)

if mode == 'listall':
    for d, s in sorted(M):
        print('%s\t%s' % (d[len(EV):], s.name if s.is_file() else 'not written yet'))
    sys.exit(0)

assert mode == 'write'
N, report_src, SUBSTAGE = sys.argv[2], pathlib.Path(sys.argv[3]), sys.argv[4]
assert re.match(r'^stage_[0-9]+$', SUBSTAGE) and report_src.is_absolute()
root = SP / ('fcv_stage_%s' % N) / 'place'
assert not root.parent.exists(), 'staging root exists'
plan = list(M)
n_map = len(plan)
nan = SP / 'fcv_orch_evidence/nanoda'
n_nan = 0
for p in sorted(nan.rglob('*')):
    assert not p.is_symlink()
    if p.is_file():
        plan.append((EV + 'nanoda/' + p.relative_to(nan).as_posix(), p)); n_nan += 1
sub = SP / 'fcv' / SUBSTAGE / 'place'
subman = {}
for l in open(SP / 'fcv' / SUBSTAGE / 'MANIFEST.txt', encoding='utf-8'):
    f = re.split(r'\s{2,}|\t', l.rstrip('\n'))
    if len(f) >= 3:
        subman[f[2].strip()] = (f[0], int(f[1]))
nsub = 0
for p in sorted(sub.rglob('*')):
    assert not p.is_symlink(), 'link in the subagent tree'
    if p.is_file():
        d = p.relative_to(sub).as_posix()
        assert d in subman and subman[d] == (sha(p), p.stat().st_size), 'not as in the subagent manifest: %s' % d
        plan.append((d, p)); nsub += 1
assert nsub == len(subman), 'the subagent manifest lists %d files, its tree holds %d' % (len(subman), nsub)
n_rec = 0
for name, src in (('left_out.txt', SP / 'fcv' / SUBSTAGE / 'left_out.txt'), ('NOTES.txt', SP / 'fcv' / SUBSTAGE / 'NOTES.txt'),
                  ('MANIFEST.txt', SP / 'fcv' / SUBSTAGE / 'MANIFEST.txt'),
                  ('stage_map.tsv', SP / 'fcv' / ('stage_map_%s.tsv' % SUBSTAGE.split('_')[1]))):
    if name == 'NOTES.txt' and not src.is_file():
        continue  # optional: the subagent's notes on its staging tree, if it wrote any
    plan.append((PR + 'subagent_staging/' + name, src)); n_rec += 1
plan.append((REPORT, report_src))
dsts = [d for d, s in plan]
assert len(dsts) == len(set(dsts)), 'a destination is claimed twice: %s' % sorted(d for d in set(dsts) if dsts.count(d) > 1)[:5]
missing = [d for d, s in plan if not s.is_file()]
assert not missing, 'missing sources: %s' % missing[:8]
bad = [(d, faults(d)) for d, s in plan if faults(d)]
assert not bad, 'faults: %s' % bad[:8]
outside = [d for d in dsts if not (d.startswith(EV) or d == REPORT)]
assert not outside, 'destination outside the evidence folder: %s' % outside[:5]
for d, s in plan:
    out = root / d
    out.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(s, out)
    os.chmod(out, 0o644)
    assert sha(out) == sha(s)
rows = []
for d in sorted(dsts):
    rows.append((sha(root / d), (root / d).stat().st_size, d))
ev_now = sorted(p.relative_to(REPO).as_posix() for p in (REPO / EV).rglob('*') if p.is_file())
assert not ev_now and not (REPO / EV).exists(), 'the evidence folder exists in the repository'
for d in sorted(PLACED + ev_now):
    assert d not in dsts
    rows.append((sha(REPO / d), (REPO / d).stat().st_size, d))
rows.sort(key=lambda r: r[2])
man = root / (EV + 'MANIFEST.sha256')
assert not man.exists() and not (REPO / EV / 'MANIFEST.sha256').exists()
with open(man, 'w', encoding='utf-8') as f:
    for h, n, d in rows:
        f.write('%s  %d  %s\n' % (h, n, d))
os.chmod(man, 0o644)
with open(root.parent / 'stage_map.tsv', 'w', encoding='utf-8') as f:
    for d, s in sorted(plan):
        f.write('%s\t%s\n' % (d, s))
with open(root.parent / 'staged_paths.txt', 'w', encoding='utf-8') as f:
    for d in sorted(dsts + [EV + 'MANIFEST.sha256']):
        f.write(d + '\n')
assert len(plan) == n_map + n_nan + nsub + n_rec + 1
print('staged files: %d (session map %d, nanoda %d, subagent tree %d, the subagent\'s staging records %d, report 1) + the manifest' % (
    len(plan), n_map, n_nan, nsub, n_rec))
print('manifest lines: %d (staged %d + already placed %d: %d source and record files, %d files in the evidence folder)' % (
    len(rows), len(plan), len(PLACED) + len(ev_now), len(PLACED), len(ev_now)))
print('bytes staged: %d | manifest sha256 %s' % (sum((root / d).stat().st_size for d in dsts), sha(man)))
print('staging root:', root)
