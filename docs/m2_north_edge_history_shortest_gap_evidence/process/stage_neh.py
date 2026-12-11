#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): build the staging tree of the
milestone's files that are not yet in the repository, in scratch, and the evidence manifest. Written from the
staging script of the previous Lean round (stage_agv.py): the mechanics are its own; the map is this round's.

usage: python3 -I stage_neh.py list
       python3 -I stage_neh.py listall      (every destination of the session's map with its source's file name)
       python3 -I stage_neh.py write <N> <report source file> <the subagent's stage folder name: stage_<k>>

`list` prints the session's own map (destination, source), the missing sources, the empty sources and the naming
faults, and writes nothing. `write` creates SP/neh_stage_<N>/place/ (which must not exist) and copies into it, at
repository-relative paths: (1) the session's files of the map below; (2) the session's staged nanoda evidence
(SP/neh_orch_evidence/nanoda); (3) the subagent's staging tree (SP/neh/stage_<k>/place), file by file, each file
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
R = SP / 'review_neh'
X = SP / 'neh_orch_stage_inputs'
EV = 'docs/m2_north_edge_history_shortest_gap_evidence/'
REPORT = 'docs/m2_north_edge_history_shortest_gap_report.md'
PLACED = ['docs/m2_north_edge_history_shortest_gap_instruction_verbatim.md',
          'TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean',
          'TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean',
          'scripts/plateau_north_edge_history/KernelAudit.lean', 'scripts/plateau_north_edge_history/TheoremStatements.lean',
          'scripts/plateau_north_edge_history/check_outputs.py', 'scripts/plateau_north_edge_history/expected_theorem_statements.txt',
          'scripts/plateau_north_edge_history/verify_plateau_north_edge_history.sh']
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
        ('targets_fixed.lean.txt', SP / 'neh_inputs_open/targets_fixed.lean'),
        ('targets_fixed_out.txt', SP / 'neh_inputs_open/targets_fixed_out.txt'),
        ('lean_files_no_replay.txt', SP / 'neh_inputs_open/lean_files_no_replay.txt'),
        ('frozen_eight.sha256', R / 'frozen_eight.sha256'),
        ('inherited_44_paths.txt', R / 'inherited_44_paths.txt'),
        ('inherited_44_lstree.txt', R / 'inherited_44_lstree.txt'),
        ('make_conform_orch_neh.py', R / 'make_conform_orch_neh.py'),
        ('conform_part2.lean.txt', R / 'conform_part2.lean.txt'),
        ('conform_orch_precheck.lean.txt', R / 'conform_orch_precheck.lean'),
        ('conform_orch.lean.txt', R / 'conform_orch.lean'),
        ('conform_orch_out_on_first_handback_bytes.txt', R / 'conform_orch_out.txt'),
        ('conform_orch_out.txt', R / 'conform_orch_out_final.txt'),
        ('conform_corrections_orch.lean.txt', R / 'conform_corrections_orch.lean'),
        ('conform_corrections_orch_attempt1_exit_1.lean.txt', R / 'conform_corrections_orch_attempt1.lean'),
        ('conform_corrections_out_attempt1_exit_1.txt', R / 'conform_corrections_out_1.txt'),
        ('conform_corrections_orch_attempt2_passed.lean.txt', R / 'conform_corrections_orch_attempt2_passed.lean'),
        ('conform_corrections_more_orch.lean.txt', R / 'conform_corrections_more_orch.lean'),
        ('conform_corrections_orch_as_first_elaborated.lean.txt', R / 'conform_corrections_orch_run3_comments_as_first_elaborated.lean'),
        ('conform_corrections_more_orch_as_first_elaborated.lean.txt', R / 'conform_corrections_more_orch_run1_comments_as_first_elaborated.lean'),
        ('conform_corrections_more_orch_as_issued_with_phase6.lean.txt', R / 'conform_corrections_more_orch_run2_comments_as_issued_with_phase6.lean'),
        ('pp_compare_neh.py', R / 'pp_compare_neh.py'),
        ('pp_compare_output.txt', R / 'pp_compare_output.txt'),
        ('signatures_vs_targets_neh.py', R / 'signatures_vs_targets_neh.py'),
        ('signatures_vs_targets_output_development.txt', R / 'signatures_vs_targets_dev_output.txt'),
        ('signatures_vs_targets_output_record.txt', R / 'signatures_vs_targets_record_output.txt'),
        ('source_compare_neh.py', R / 'source_compare_neh.py'),
        ('source_compare_neh_first_version_named_a_file_that_does_not_exist.py', R / 'source_compare_neh.py.r1_named_a_file_that_does_not_exist'),
        ('source_compare_output.txt', R / 'source_compare_output.txt'),
        ('source_compare_output_first_version.txt', R / 'source_compare_output_r1_named_a_file_that_does_not_exist.txt'),
        ('inherited_attributions_neh.py', R / 'inherited_attributions_neh.py'),
        ('inherited_attributions_ColumnHistory_output.txt', R / 'inherited_attributions_ColumnHistory_output.txt'),
        ('inherited_attributions_GapThreeCriterion_output.txt', R / 'inherited_attributions_GapThreeCriterion_output.txt'),
        ('controls_table_neh_first_version_expected_another_line_format.py', R / 'controls_table_neh.py.r0_expected_the_previous_rounds_line_format'),
        ('controls_table_output_first_version_exit_1.txt', R / 'controls_table_output_r0_line_format_not_matched.txt'),
        ('driver_vs_model_neh.py', R / 'driver_vs_model_neh.py'), ('driver_vs_model_output.txt', R / 'driver_vs_model_output.txt'),
        ('controls_table_neh.py', R / 'controls_table_neh.py'), ('controls_table_output.txt', R / 'controls_table_output.txt'),
        ('make_my_sample_neh.py', R / 'make_my_sample_neh.py'), ('my_checker_sample_neh.py', R / 'my_checker_sample_neh.py'),
        ('my_checker_sample_output.txt', R / 'my_checker_sample_dev_output.txt'),
        ('my_checker_run_on_record_output.txt', R / 'my_checker_run_on_record_output.txt'),
        ('make_checkout_neh.sh.txt', R / 'make_checkout_neh.sh'), ('make_checkout_output.txt', R / 'make_checkout_output.txt'),
        ('outputs_identity_check_neh.py', R / 'outputs_identity_check_neh.py'),
        ('outputs_identity_check_output.txt', R / 'outputs_identity_check_output.txt'),
        ('record_run_writes_check_neh.sh.txt', R / 'record_run_writes_check_neh.sh'),
        ('record_run_writes_check_output_run1_checkout.txt', R / 'record_run_writes_check_output_run1_checkout.txt'),
        ('record_run_writes_check_output_run1_repository.txt', R / 'record_run_writes_check_output_run1_repository.txt'),
        ('record_run_writes_check_output_runs2to8_and_build.txt', R / 'record_run_writes_check_output_runs2to8_and_build.txt'),
        ('calls_while_run1_ran_output.txt', R / 'calls_while_run1_ran_output.txt'),
        ('no_eval_check_neh.sh.txt', R / 'no_eval_check_neh.sh'),
        ('no_eval_check_output.txt', R / 'no_eval_check_output_after_P3.txt'),
        ('no_eval_check_before_placement_output.txt', X / 'no_eval_check_before_placement_output.txt'),
        ('olean_bytes_compare_output.txt', R / 'olean_bytes_compare_output.txt'),
        ('check_subagent_stage_neh.py', R / 'check_subagent_stage_neh.py'),
        ('check_subagent_stage_neh_first_version_not_adapted.py', R / 'check_subagent_stage_neh.py.r0_without_the_all_gap_sharing_folders'),
        ('check_subagent_stage_1_output_of_the_first_tool_version.txt', R / 'check_subagent_stage_output_1_r0_tool_without_the_all_gap_sharing_folders.txt'),
        ('check_subagent_stage_final_output.txt', X / 'check_subagent_stage_final_output.txt'),
        ('privacy_counts_neh.py', R / 'privacy_counts_neh.py'),
        ('main_text_check_neh.py', R / 'main_text_check_neh.py'),
        ('main_text_check_output.txt', X / 'main_text_check_output.txt'),
        ('cite_check_neh.py', R / 'cite_check_neh.py'),
        ('cite_check_output.txt', X / 'cite_check_output.txt'),
        ('decl_cite_check_neh.py', R / 'decl_cite_check_neh.py'),
        ('decl_cite_check_output.txt', X / 'decl_cite_check_output.txt'),
        ('readme_paths_check_neh.py', R / 'readme_paths_check_neh.py'),
        ('readme_paths_check_output.txt', X / 'readme_paths_check_output.txt'),
        ('readme_paths_check_nanoda_output.txt', X / 'readme_paths_check_nanoda_output.txt'),
        ('subagent_compaction_marks_neh.py', R / 'subagent_compaction_marks_neh.py'),
        ('subagent_compaction_marks_output.txt', X / 'subagent_compaction_marks_output.txt'),
        ('untracked_list_digest.txt', X / 'untracked_list_digest.txt'),
        ('subagent_process_commands_neh.py', R / 'subagent_process_commands_neh.py'),
        ('subagent_process_commands_output.txt', X / 'subagent_process_commands_output.txt'),
        ('runs_of_record_commands_neh.py', R / 'runs_of_record_commands_neh.py'),
        ('runs_of_record_commands_output.txt', X / 'runs_of_record_commands_output.txt'),
        ('my_process_commands_neh.py', R / 'my_process_commands_neh.py'),
        ('my_process_commands_output.txt', X / 'my_process_commands_output.txt'),
        ('cross_overlap_neh.py', R / 'cross_overlap_neh.py'),
        ('cross_overlap_output.txt', X / 'cross_overlap_output.txt'),
        ('my_closed_modules_and_writes_neh.py', R / 'my_closed_modules_and_writes_neh.py'),
        ('my_closed_modules_and_writes_output.txt', X / 'my_closed_modules_and_writes_output.txt'),
        ('my_nanoda_folder_calls_neh.py', R / 'my_nanoda_folder_calls_neh.py'),
        ('my_nanoda_folder_calls_output.txt', X / 'my_nanoda_folder_calls_output.txt'),
        ('my_inherited_displays_neh.py', R / 'my_inherited_displays_neh.py'),
        ('my_inherited_displays_output.txt', X / 'my_inherited_displays_output.txt'),
        ('my_inherited_displays_structure_neh.py', R / 'my_inherited_displays_structure_neh.py'),
        ('my_inherited_displays_structure_output.txt', X / 'my_inherited_displays_structure_output.txt'),
        ('my_inherited_displays_supplement_neh.py', R / 'my_inherited_displays_supplement_neh.py'),
        ('my_inherited_displays_supplement_output.txt', X / 'my_inherited_displays_supplement_output.txt'),
        ('scripts_lean_no_eval_output.txt', R / 'scripts_lean_no_eval_output.txt'),
        ('subagent_inherited_reads_neh.py', R / 'subagent_inherited_reads_neh.py'),
        ('subagent_process_command_lines_neh.py', R / 'subagent_process_command_lines_neh.py'),
        ('subagent_process_command_lines_output.txt', X / 'subagent_process_command_lines_output.txt'),
        ('subagent_inherited_reads_output.txt', X / 'subagent_inherited_reads_output.txt'),
        ('my_frozen_rehashes_neh.py', R / 'my_frozen_rehashes_neh.py'),
        ('my_frozen_rehashes_output.txt', X / 'my_frozen_rehashes_output.txt'),
        ('frozen_eight_rehash_outputs.txt', X / 'frozen_eight_rehash_outputs.txt'),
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
        ('make_audits_file.sh.txt', R / 'make_audits_file.sh'), ('calls_in_window.py', R / 'calls_in_window.py'),
        ('find_send_stamp.py', R / 'find_send_stamp.py'), ('handback_sentences.py', R / 'handback_sentences.py'),
        ('my_calls_since.py', R / 'my_calls_since.py'), ('extract_sent.py', R / 'extract_sent.py'),
        ('error_results_neh.py', R / 'error_results_neh.py'),
        ('extract_commission_neh.py', R / 'extract_commission_neh.py'), ('compose_verbatim.py', R / 'compose_verbatim.py'),
        ('verbatim_header_TEMPLATE.md', R / 'verbatim_header_TEMPLATE.md'), ('quote_check_brief.py', R / 'quote_check_brief.py'),
        ('fill_quotes_neh.py', R / 'fill_quotes_neh.py'),
        # NOT staged: check.sh and baseline.sh (they hold the patterns that filter the author's untracked entries)
        ('adapt_tools_neh.py', R / 'adapt_tools_neh.py'),
        ('stage_neh.py', R / 'stage_neh.py'), ('stage_nanoda_neh.py', R / 'stage_nanoda_neh.py'),
        ('verify_commit_neh.py', R / 'verify_commit_neh.py'), ('compare_placed_neh.py', R / 'compare_placed_neh.py'),
        ('extract_handback_neh.py', R / 'extract_handback_neh.py'),
        ('make_final_inputs_neh.sh.txt', R / 'make_final_inputs_neh.sh'),
        ('briefs/brief_phase1.md', SP / 'neh_inputs_open/brief_neh.md'),
        ('briefs/brief_phase1b.md', SP / 'neh_inputs_phase1b/brief_neh_phase1b.md'),
        ('briefs/make_brief_phase1b_neh.py', R / 'make_brief_phase1b_neh.py'),
        ('briefs/make_brief_phase2_neh.py', R / 'make_brief_phase2_neh.py'),
        ('briefs/make_brief_phase3_neh.py', R / 'make_brief_phase3_neh.py'),
        ('briefs/brief_phase3_first_filled_draft_not_sent.md', R / 'brief_neh_phase3_DRAFT_1_not_sent.md'),
        ('make_verbatim_header_neh.py', R / 'make_verbatim_header_neh.py'),
        ('briefs/brief_phase2.md', SP / 'neh_inputs_phase2/brief_neh_phase2.md'),
        ('briefs/brief_phase3.md', SP / 'neh_inputs_phase3/brief_neh_phase3.md'),
        ('briefs/brief_phase4.md', SP / 'neh_inputs_phase4/brief_neh_phase4.md'),
        ('briefs/session_figures_phase4.txt', SP / 'neh_inputs_phase4/session_figures.txt'),
        ('briefs/my_failures_to_phase4.txt', SP / 'neh_inputs_phase4/my_failures.txt')):
    add(PR + name, src)
for name, src in (('make_listing_neh.py', R / 'make_listing_neh.py'), ('my_name_check_neh.py', R / 'my_name_check_neh.py'),
                  ('relative_paths_all_rows.py', R / 'relative_paths_all_rows.py'),
                  ('fill_readme_neh.py', R / 'fill_readme_neh.py'),
                  ('patch_texts_v2_neh.py', R / 'patch_texts_v2_neh.py'), ('patch_texts_v3_neh.py', R / 'patch_texts_v3_neh.py'),
                  ('patch_texts_v4_neh.py', R / 'patch_texts_v4_neh.py')):
    opt(PR + name, src)
# the bodies of ALL the subagent's hand-backs (taken from the session's record by script):
# subagent_handback_P<x>.txt -> process/subagent_handback_phase<x>.txt
for p in sorted(R.glob('subagent_handback_P*.txt')):
    add(PR + p.name.replace('subagent_handback_P', 'subagent_handback_phase'), p)
for d in sorted(SP.glob('neh_inputs_phase[5-9]*')) + sorted(SP.glob('neh_inputs_commit')):
    for p in sorted(d.iterdir()):
        if p.is_file():
            add(PR + 'briefs/' + d.name.replace('neh_inputs_', '') + '/' + p.name, p)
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
root = SP / ('neh_stage_%s' % N) / 'place'
assert not root.parent.exists(), 'staging root exists'
plan = list(M)
n_map = len(plan)
nan = SP / 'neh_orch_evidence/nanoda'
n_nan = 0
for p in sorted(nan.rglob('*')):
    assert not p.is_symlink()
    if p.is_file():
        plan.append((EV + 'nanoda/' + p.relative_to(nan).as_posix(), p)); n_nan += 1
assert n_nan > 0, 'the staged nanoda evidence is missing'
sub = SP / 'neh' / SUBSTAGE / 'place'
subman = {}
for l in open(SP / 'neh' / SUBSTAGE / 'MANIFEST.txt', encoding='utf-8'):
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
for name, src in (('left_out.txt', SP / 'neh' / SUBSTAGE / 'left_out.txt'), ('NOTES.txt', SP / 'neh' / SUBSTAGE / 'NOTES.txt'),
                  ('MANIFEST.txt', SP / 'neh' / SUBSTAGE / 'MANIFEST.txt'),
                  ('stage_map.tsv', SP / 'neh' / ('stage_map_%s.tsv' % SUBSTAGE.split('_')[1]))):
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
