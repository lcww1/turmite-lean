#!/usr/bin/env python3
"""Orchestrator (agv, the all-gap visit criterion and public next-lap sharing): build the staging tree of the
milestone's files that are not yet in the repository, in scratch, and the evidence manifest. Written from the
staging script of the previous Lean round (stage_fcv.py): the mechanics are its own; the map is this round's.

usage: python3 -I stage_agv.py list
       python3 -I stage_agv.py listall      (every destination of the session's map with its source's file name)
       python3 -I stage_agv.py write <N> <report source file> <the subagent's stage folder name: stage_<k>>

`list` prints the session's own map (destination, source), the missing sources, the empty sources and the naming
faults, and writes nothing. `write` creates SP/agv_stage_<N>/place/ (which must not exist) and copies into it, at
repository-relative paths: (1) the session's files of the map below; (2) the session's staged nanoda evidence
(SP/agv_orch_evidence/nanoda); (3) the subagent's staging tree (SP/agv/stage_<k>/place), file by file, each file
checked against the subagent's own MANIFEST.txt (sha256 and size); (3b) the subagent's staging records (its left-out
list, its notes if any, manifest and map) under process/subagent_staging/; (4) the report. It refuses a destination
that exists in the repository or is claimed twice, a name outside [A-Za-z0-9_.-], a forbidden suffix (.lean, .olean,
.ilean, .ndjson) under docs/, and a link. Then it writes the evidence manifest MANIFEST.sha256 (one line per file:
sha256, two spaces, size in bytes, two spaces, repository-relative path) for EVERY file of the milestone except the
manifest itself: the staged files and the files already placed in the repository (the verbatim record, the two
modules, the five driver files; the evidence folder itself does not exist before the placement). Copies are byte
copies with mode 644. No file content is displayed. The printed breakdown of the staged files sums to the printed
total (asserted). An entry of the map marked optional is taken only if its source exists when the script runs."""
import hashlib, os, pathlib, re, shutil, sys

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
REPO = pathlib.Path('/Users/liamwelsh/Claude/turmite-lean')
R = SP / 'review_agv'
X = SP / 'agv_orch_stage_inputs'
EV = 'docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence/'
REPORT = 'docs/m2_all_gap_visit_criterion_next_lap_sharing_report.md'
PLACED = ['docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md',
          'TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean',
          'TurmiteLean/Highways/PlateauAllGapSharing/NextLapSharing.lean',
          'scripts/plateau_all_gap_sharing/KernelAudit.lean', 'scripts/plateau_all_gap_sharing/TheoremStatements.lean',
          'scripts/plateau_all_gap_sharing/check_outputs.py', 'scripts/plateau_all_gap_sharing/expected_theorem_statements.txt',
          'scripts/plateau_all_gap_sharing/verify_plateau_all_gap_sharing.sh']
BAD = ('.lean', '.olean', '.ilean', '.ndjson')

OC, PR = EV + 'orchestrator_checks/', EV + 'process/'
M = []
OPTIONAL_ABSENT = []


def add(dst, src):
    M.append((dst, pathlib.Path(src)))


def opt(dst, src):
    if pathlib.Path(src).is_file():
        add(dst, src)
    else:
        OPTIONAL_ABSENT.append(dst)


# (a) the session's checks: scripts as they ran and their outputs (R = the review folder; X = files made for staging)
for name, src in (
        ('targets_fixed.lean.txt', SP / 'agv_inputs_open/targets_fixed.lean'),
        ('targets_fixed_out.txt', SP / 'agv_inputs_open/targets_fixed_out.txt'),
        ('targets_fixed_out_rerun.txt', R / 'targets_fixed_out_rerun.txt'),
        ('lean_files_no_replay.txt', SP / 'agv_inputs_open/lean_files_no_replay.txt'),
        ('make_conform_orch_agv.py', R / 'make_conform_orch_agv.py'),
        ('make_conform_orch_agv_first_version_real_mode_lacked_an_import.py', R / 'make_conform_orch_agv.py.r0_real_mode_lacked_the_ShortestGap_import'),
        ('conform_part2.lean.txt', R / 'conform_part2.lean.txt'),
        ('conform_orch_precheck.lean.txt', R / 'conform_orch_precheck.lean'),
        ('conform_orch.lean.txt', R / 'conform_orch.lean'),
        ('conform_orch_as_first_run_exit_1.lean.txt', R / 'conform_orch_r0_missing_import.lean'),
        ('conform_orch_out_first_run_exit_1.txt', R / 'conform_orch_out_r0_missing_import.txt'),
        ('conform_orch_out.txt', R / 'conform_orch_out.txt'),
        ('pp_compare_agv.py', R / 'pp_compare_agv.py'),
        ('pp_compare_agv_first_version_docstring_spoke_of_eight.py', R / 'pp_compare_agv.py.r0_docstring_spoke_of_eight'),
        ('pp_compare_output.txt', R / 'pp_compare_output.txt'),
        ('signatures_vs_targets_agv.py', R / 'signatures_vs_targets_agv.py'),
        ('signatures_vs_targets_agv_first_version_docstring_spoke_of_eight.py', R / 'signatures_vs_targets_agv.py.r0_docstring_spoke_of_eight'),
        ('signatures_vs_targets_output_development.txt', R / 'signatures_vs_targets_dev_output.txt'),
        ('signatures_vs_targets_output_record.txt', R / 'signatures_vs_targets_record_output.txt'),
        ('source_compare_agv.py', R / 'source_compare_agv.py'),
        ('source_compare_agv_first_version_trailing_colon_not_handled.py', R / 'source_compare_agv.py.r0_trailing_colon_not_handled'),
        ('source_compare_output.txt', R / 'source_compare_output.txt'),
        ('source_compare_output_first_run.txt', R / 'source_compare_output_r0_trailing_colon_not_handled.txt'),
        ('inherited_attributions_agv.py', R / 'inherited_attributions_agv.py'),
        ('inherited_attributions_VisitCriterion_output.txt', R / 'inherited_attributions_VisitCriterion_output.txt'),
        ('inherited_attributions_NextLapSharing_output.txt', R / 'inherited_attributions_NextLapSharing_output.txt'),
        ('driver_vs_model_agv.py', R / 'driver_vs_model_agv.py'), ('driver_vs_model_output.txt', R / 'driver_vs_model_output.txt'),
        ('controls_table_agv.py', R / 'controls_table_agv.py'), ('controls_table_output.txt', R / 'controls_table_output.txt'),
        ('make_my_sample_agv.py', R / 'make_my_sample_agv.py'), ('my_checker_sample_agv.py', R / 'my_checker_sample_agv.py'),
        ('my_checker_sample_output.txt', R / 'my_checker_sample_dev_output.txt'),
        ('my_checker_run_on_record_output.txt', R / 'my_checker_run_on_record_output.txt'),
        ('make_checkout_agv.sh.txt', R / 'make_checkout_agv.sh'), ('make_checkout_output.txt', R / 'make_checkout_output.txt'),
        ('outputs_identity_check_agv.py', R / 'outputs_identity_check_agv.py'),
        ('outputs_identity_check_output.txt', R / 'outputs_identity_check_output.txt'),
        ('record_run_writes_check_agv.sh.txt', R / 'record_run_writes_check_agv.sh'),
        ('record_run_writes_check_output_run1_checkout.txt', R / 'record_run_writes_check_output_run1_checkout.txt'),
        ('record_run_writes_check_output_run1_repository.txt', R / 'record_run_writes_check_output_run1_repository.txt'),
        ('record_run_writes_check_output_runs2to7_and_build.txt', R / 'record_run_writes_check_output_runs2to7_and_build.txt'),
        ('calls_while_run1_ran_output.txt', R / 'calls_while_run1_ran_output.txt'),
        ('no_eval_check_agv.sh.txt', R / 'no_eval_check_agv.sh'),
        ('no_eval_check_output.txt', R / 'no_eval_check_output_after_P3.txt'),
        ('no_eval_check_before_placement_output.txt', X / 'no_eval_check_before_placement_output.txt'),
        ('olean_bytes_compare_output.txt', R / 'olean_bytes_compare_output.txt'),
        ('check_subagent_stage_agv.py', R / 'check_subagent_stage_agv.py'),
        ('check_subagent_stage_final_output.txt', X / 'check_subagent_stage_final_output.txt'),
        ('privacy_counts_agv.py', R / 'privacy_counts_agv.py'),
        ('main_text_check_agv.py', R / 'main_text_check_agv.py'),
        ('main_text_check_agv_first_form_label_names_one_limit.py', R / 'main_text_check_agv.py.r0'),
        ('main_text_check_agv_second_form_syntax_error.py', R / 'main_text_check_agv.py.r1_syntax_error'),
        ('main_text_check_output.txt', X / 'main_text_check_output.txt'),
        ('cite_check_agv.py', R / 'cite_check_agv.py'),
        ('cite_check_output.txt', X / 'cite_check_output.txt'),
        ('decl_cite_check_agv.py', R / 'decl_cite_check_agv.py'),
        ('decl_cite_check_output.txt', X / 'decl_cite_check_output.txt'),
        ('readme_paths_check_agv.py', R / 'readme_paths_check_agv.py'),
        ('readme_paths_check_output.txt', X / 'readme_paths_check_output.txt'),
        ('readme_paths_check_nanoda_output.txt', X / 'readme_paths_check_nanoda_output.txt'),
        ('subagent_compaction_marks_agv.py', R / 'subagent_compaction_marks_agv.py'),
        ('subagent_compaction_marks_output.txt', X / 'subagent_compaction_marks_output.txt'),
        ('untracked_list_digest.txt', X / 'untracked_list_digest.txt'),
        ('subagent_process_commands_agv.py', R / 'subagent_process_commands_agv.py'),
        ('subagent_process_commands_output.txt', X / 'subagent_process_commands_output.txt'),
        ('runs_of_record_commands_agv.py', R / 'runs_of_record_commands_agv.py'),
        ('runs_of_record_commands_output.txt', X / 'runs_of_record_commands_output.txt'),
        ('my_process_commands_agv.py', R / 'my_process_commands_agv.py'),
        ('my_process_commands_output.txt', X / 'my_process_commands_output.txt'),
        ('my_nanoda_folder_calls_agv.py', R / 'my_nanoda_folder_calls_agv.py'),
        ('my_nanoda_folder_calls_output.txt', X / 'my_nanoda_folder_calls_output.txt'),
        ('my_inherited_displays_agv.py', R / 'my_inherited_displays_agv.py'),
        ('my_inherited_displays_output.txt', X / 'my_inherited_displays_output.txt'),
        ('my_inherited_displays_agv_first_form_saw_two_path_variables.py', R / 'my_inherited_displays_agv.py.r0'),
        ('my_inherited_displays_output_first_form.txt', R / 'my_inherited_displays_output_now_r0.txt'),
        ('my_inherited_displays_structure_agv.py', R / 'my_inherited_displays_structure_agv.py'),
        ('my_inherited_displays_structure_output.txt', X / 'my_inherited_displays_structure_output.txt'),
        ('scripts_lean_no_eval_output.txt', R / 'scripts_lean_no_eval_output.txt'),
        ('privacy_counts_nanoda_trial_output.txt', R / 'privacy_counts_nanoda_trial_output.txt'),
        ('relative_paths_by_phase_output.txt', X / 'relative_paths_by_phase_output.txt'),
        ('check_before_launch_output.txt', X / 'check_before_launch_output.txt'),
        ('check_before_final_placement_output.txt', X / 'check_before_final_placement_output.txt')):
    add(OC + name, src)
for p in sorted(X.glob('check_after_phase*_output.txt')) + sorted(X.glob('check_subagent_stage_[0-9]*_output.txt')) \
        + sorted(X.glob('main_text_check_output_v*.txt')) + sorted(X.glob('cite_check_output_v*.txt')) \
        + sorted(X.glob('decl_cite_check_output_v*.txt')) + sorted(X.glob('extra_*')):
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
        ('multi_call_messages.py', R / 'multi_call_messages.py'), ('relative_paths.py', R / 'relative_paths.py'),
        ('relative_paths_all_rows.py', R / 'relative_paths_all_rows.py'),
        ('make_audits_file.sh.txt', R / 'make_audits_file.sh'), ('calls_in_window.py', R / 'calls_in_window.py'),
        ('find_send_stamp.py', R / 'find_send_stamp.py'), ('handback_sentences.py', R / 'handback_sentences.py'),
        ('my_calls_since.py', R / 'my_calls_since.py'), ('extract_sent.py', R / 'extract_sent.py'),
        ('error_results_agv.py', R / 'error_results_agv.py'),
        ('extract_commission_agv.py', R / 'extract_commission_agv.py'), ('compose_verbatim.py', R / 'compose_verbatim.py'),
        ('verbatim_header_TEMPLATE.md', R / 'verbatim_header_TEMPLATE.md'), ('quote_check_brief.py', R / 'quote_check_brief.py'),
        ('fill_quotes_agv.py', R / 'fill_quotes_agv.py'),
        # NOT staged: check.sh and baseline.sh (they hold the patterns that filter the author's untracked entries)
        ('adapt_tools_agv.py', R / 'adapt_tools_agv.py'),
        ('stage_agv.py', R / 'stage_agv.py'), ('stage_nanoda_agv.py', R / 'stage_nanoda_agv.py'),
        ('verify_commit_agv.py', R / 'verify_commit_agv.py'), ('compare_placed_agv.py', R / 'compare_placed_agv.py'),
        ('extract_handback_agv.py', R / 'extract_handback_agv.py'),
        ('make_final_inputs_agv.sh.txt', R / 'make_final_inputs_agv.sh'),
        ('briefs/brief_phase1.md', SP / 'agv_inputs_open/brief_agv.md'),
        ('briefs/brief_phase2.md', SP / 'agv_inputs_phase2/brief_agv_phase2.md'),
        ('briefs/brief_phase3.md', SP / 'agv_inputs_phase3/brief_agv_phase3.md'),
        ('briefs/brief_phase4.md', SP / 'agv_inputs_phase4/brief_agv_phase4.md'),
        ('briefs/session_figures_phase4.txt', SP / 'agv_inputs_phase4/session_figures.txt'),
        ('briefs/my_failures_to_phase4.txt', SP / 'agv_inputs_phase4/my_failures.txt')):
    add(PR + name, src)
for name, src in (('make_listing_agv.py', R / 'make_listing_agv.py'), ('my_name_check_agv.py', R / 'my_name_check_agv.py'),
                  ('fill_readme_agv.py', R / 'fill_readme_agv.py'),
                  ('patch_texts_v2_agv.py', R / 'patch_texts_v2_agv.py'), ('patch_texts_v3_agv.py', R / 'patch_texts_v3_agv.py'),
                  ('patch_texts_v4_agv.py', R / 'patch_texts_v4_agv.py')):
    opt(PR + name, src)
# the bodies of ALL the subagent's hand-backs (taken from the session's record by script):
# subagent_handback_P<x>.txt -> process/subagent_handback_phase<x>.txt
for p in sorted(R.glob('subagent_handback_P*.txt')):
    add(PR + p.name.replace('subagent_handback_P', 'subagent_handback_phase'), p)
for d in sorted(SP.glob('agv_inputs_phase[5-9]*')) + sorted(SP.glob('agv_inputs_commit')):
    for p in sorted(d.iterdir()):
        if p.is_file():
            add(PR + 'briefs/' + d.name.replace('agv_inputs_', '') + '/' + p.name, p)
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
    empty = [d for d, s in M if s.is_file() and s.stat().st_size == 0]
    bad = [(d, faults(d)) for d, s in M if faults(d)]
    print('session map: %d destinations | sources missing: %d | empty sources: %d | naming or existence faults: %d | optional entries absent: %d' % (
        len(M), len(missing), len(empty), len(bad), len(OPTIONAL_ABSENT)))
    for d in missing:
        print('   MISSING SOURCE for', d[len(EV):])
    for d in empty:
        print('   EMPTY SOURCE for', d[len(EV):])
    for d, f in bad:
        print('   FAULT', f, d)
    for d in OPTIONAL_ABSENT:
        print('   optional, absent:', d[len(EV):])
    sys.exit(0)

if mode == 'listall':
    for d, s in sorted(M):
        print('%s\t%s' % (d[len(EV):], s.name if s.is_file() else 'not written yet'))
    sys.exit(0)

assert mode == 'write'
N, report_src, SUBSTAGE = sys.argv[2], pathlib.Path(sys.argv[3]), sys.argv[4]
assert re.match(r'^stage_[0-9]+$', SUBSTAGE) and report_src.is_absolute()
root = SP / ('agv_stage_%s' % N) / 'place'
assert not root.parent.exists(), 'staging root exists'
plan = list(M)
n_map = len(plan)
nan = SP / 'agv_orch_evidence/nanoda'
n_nan = 0
for p in sorted(nan.rglob('*')):
    assert not p.is_symlink()
    if p.is_file():
        plan.append((EV + 'nanoda/' + p.relative_to(nan).as_posix(), p)); n_nan += 1
assert n_nan > 0, 'the staged nanoda evidence is missing'
sub = SP / 'agv' / SUBSTAGE / 'place'
subman = {}
for l in open(SP / 'agv' / SUBSTAGE / 'MANIFEST.txt', encoding='utf-8'):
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
for name, src in (('left_out.txt', SP / 'agv' / SUBSTAGE / 'left_out.txt'), ('NOTES.txt', SP / 'agv' / SUBSTAGE / 'NOTES.txt'),
                  ('MANIFEST.txt', SP / 'agv' / SUBSTAGE / 'MANIFEST.txt'),
                  ('stage_map.tsv', SP / 'agv' / ('stage_map_%s.tsv' % SUBSTAGE.split('_')[1]))):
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
empty = [d for d in dsts if (root / d).stat().st_size == 0]
print('staged files: %d (session map %d, nanoda %d, subagent tree %d, the subagent\'s staging records %d, report 1) + the manifest' % (
    len(plan), n_map, n_nan, nsub, n_rec))
print('manifest lines: %d (staged %d + already placed %d: %d source and record files, %d files in the evidence folder)' % (
    len(rows), len(plan), len(PLACED) + len(ev_now), len(PLACED), len(ev_now)))
print('empty staged files: %d %s' % (len(empty), empty[:12]))
print('optional entries of the session map that were absent: %d %s' % (len(OPTIONAL_ABSENT), [d[len(EV):] for d in OPTIONAL_ABSENT]))
print('bytes staged: %d | manifest sha256 %s' % (sum((root / d).stat().st_size for d in dsts), sha(man)))
print('staging root:', root)
