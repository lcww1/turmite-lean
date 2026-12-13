#!/usr/bin/env python3
"""Orchestrator (lvs): write the session's map for stage_lvs.py — one line per file of the session that goes into
the evidence folder: destination relative to the evidence folder, TAB, absolute source, TAB, required|optional.
R = the session's review folder; X = SP/lvs_orch_stage_inputs (files made just before staging; optional until then).
Text only; reads directory listings of the session's own scratch folders; writes one file.
usage: python3 -I make_session_map_lvs.py <out .tsv (must not exist)>"""
import os, pathlib, sys
out = sys.argv[1]; assert not os.path.exists(out)
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
R, X, IO = SP / 'review_lvs', SP / 'lvs_orch_stage_inputs', SP / 'lvs_inputs_open'
M = []
def add(dst, src, kind='required'): M.append((dst, str(src), kind))
OC, PR = 'orchestrator_checks/', 'process/'
def pair(tool, *outs, sh=False):
    add(OC + tool + ('.txt' if sh else ''), R / tool)
    for name, src, kind in outs: add(OC + name, src, kind)
# (a) the session's checks: scripts as they ran and their outputs
for name, src in (('targets_fixed.lean.txt', IO / 'targets_fixed.lean'), ('targets_fixed_out.txt', IO / 'targets_fixed_out.txt'),
                  ('targets_printed.lean.txt', R / 'targets_printed.lean'), ('targets_printed_out.txt', R / 'targets_printed_out.txt'),
                  ('lean_files_no_replay.txt', IO / 'lean_files_no_replay.txt'), ('frozen_eight.sha256', R / 'frozen_eight.sha256'),
                  ('baseline_build_1.txt', SP / 'lvs_builds/baseline_build_1.txt'),
                  ('baseline_build_2_gap_three_closure.txt', SP / 'lvs_builds/baseline_build_2_gap_three_closure.txt'),
                  ('make_conform_orch_lvs.py', R / 'make_conform_orch_lvs.py'), ('conform_orch.lean.txt', R / 'conform_orch_draft1.lean'),
                  ('conform_orch_out_on_first_handback_bytes.txt', R / 'conform_orch_draft1_out.txt'),
                  ('conform_orch_out.txt', R / 'conform_orch_final_out.txt'),
                  ('inventory_compare_lvs_first_version_compared_two_forms_of_the_names.py', R / 'inventory_compare_lvs.py'),
                  ('controls_table_lvs_first_version_wrong_row_shape.py', R / 'controls_table_lvs_SUPERSEDED_wrong_row_shape.py'),
                  ('controls_table_output_first_version_no_row_parsed.txt', R / 'controls_table_output_SUPERSEDED_no_row_parsed.txt'),
                  ('original_checkout_touches_lvs.py', R / 'original_checkout_touches_lvs.py'),
                  ('privacy_counts_lvs.py', R / 'privacy_counts_lvs.py')):
    add(OC + name, src)
req = lambda n, s=None: (n, R / (s or n), 'required')
opt = lambda n, s=None: (n, X / (s or n), 'optional')
pair('signatures_vs_targets_lvs.py', req('signatures_vs_targets_output.txt'))
pair('rows_vs_inventory_lvs.py', req('rows_vs_inventory_output_development.txt', 'rows_vs_inventory_dev_output.txt'),
     req('rows_vs_inventory_output_record.txt', 'rows_vs_inventory_record_output.txt'))
pair('driver_vs_model_lvs.py', req('driver_vs_model_output.txt'))
pair('controls_table_lvs.py', req('controls_table_output.txt'))
pair('reproved_helpers_compare_lvs.py', req('reproved_helpers_compare_output.txt'))
pair('baseline_paths_check_lvs.py', req('baseline_paths_check_output.txt'))
pair('make_checkout_lvs.sh', req('make_checkout_output.txt'), sh=True)
pair('outputs_identity_check_lvs.py', req('outputs_identity_check_output.txt'))
pair('verifier_output_diff_kinds_lvs.py', req('verifier_output_diff_kinds_output.txt'))
pair('record_run_writes_check_lvs.sh', req('record_run_writes_check_output_run1_checkout.txt', 'record_run_writes_checkout_output.txt'),
     req('record_run_writes_check_output_phase3_worktree.txt', 'record_run_writes_repository_output.txt'), sh=True)
pair('runs_of_record_commands_lvs.py', req('runs_of_record_commands_output.txt'))
pair('subagent_inherited_reads_lvs.py', opt('subagent_inherited_reads_output.txt'))
pair('my_inherited_displays_lvs.py', opt('my_inherited_displays_output.txt'))
pair('subagent_process_commands_lvs.py', opt('subagent_process_commands_output.txt'))
pair('subagent_process_command_lines_lvs.py', opt('subagent_process_command_lines_output.txt'))
pair('my_process_commands_lvs.py', opt('my_process_commands_output.txt'))
pair('cross_overlap_lvs.py', opt('cross_overlap_output.txt'))
pair('my_closed_modules_and_writes_lvs.py', opt('my_closed_modules_and_writes_output.txt'))
pair('no_eval_check_lvs.sh', opt('no_eval_check_output.txt'), sh=True)
pair('original_checkout_state_lvs.py', opt('original_checkout_state_at_start_output.txt'), opt('original_checkout_state_after_phase3_output.txt'),
     opt('original_checkout_state_before_commit_output.txt'))
pair('original_checkout_output_for_evidence_lvs.py')
add(OC + 'original_checkout_touches_output.txt', X / 'original_checkout_touches_output.txt', 'optional')
add(OC + 'frozen_eight_check_before_staging.txt', X / 'frozen_eight_check_before_staging.txt', 'optional')
pair('subagent_compaction_marks_lvs.py', opt('subagent_compaction_marks_output.txt'))
pair('check_subagent_stage_lvs.py', opt('check_subagent_stage_output.txt'))
pair('main_text_check_lvs.py', opt('main_text_check_output.txt'))
pair('cite_check_lvs.py', opt('cite_check_output.txt'))
pair('decl_cite_check_lvs.py', opt('decl_cite_check_output.txt'))
pair('readme_paths_check_lvs.py', opt('readme_paths_check_output.txt'), opt('readme_paths_check_nanoda_output.txt'))
add(OC + 'tracked_baseline_check_summary.txt', X / 'tracked_baseline_check_summary.txt', 'optional')
if X.is_dir():
    for p in sorted(X.glob('extra_*')) + sorted(X.glob('check_subagent_stage_[0-9]*_output.txt')) + sorted(X.glob('main_text_check_output_v*.txt')) \
            + sorted(X.glob('cite_check_output_v*.txt')) + sorted(X.glob('decl_cite_check_output_v*.txt')): add(OC + p.name, p)
# (b) the process record
for name, src, kind in (
        ('orchestrator_clock.txt', X / 'orchestrator_clock.txt', 'optional'), ('clock_script.sh.txt', R / 'clock.sh', 'required'),
        ('my_failures.txt', X / 'my_failures.txt', 'optional'),
        ('orchestrator_transcript_audits.txt', X / 'orchestrator_transcript_audits.txt', 'optional'),
        ('messages_to_subagent.txt', X / 'messages_to_subagent.txt', 'optional'),
        ('commit_message.txt', X / 'commit_message.txt', 'optional')):
    add(PR + name, src, kind)
for n in ('audit_phase.py', 'paths_touched.py', 'multi_call_messages.py', 'relative_paths.py', 'relative_paths_all_rows.py',
          'calls_in_window.py', 'find_send_stamp.py', 'extract_sent.py',
          'error_results_lvs.py', 'extract_commission_lvs.py', 'extract_handback_lvs.py', 'make_verbatim_header_lvs_v2.py',
          'verbatim_header_template_v2.md', 'fill_quotes_lvs.py', 'fill_readme_lvs.py', 'adapt_tools_lvs.py',
          'adapt_nanoda_scripts_lvs.py', 'stage_lvs.py', 'stage_nanoda_lvs.py', 'make_session_map_lvs.py', 'verify_commit_lvs.py',
          'compare_placed_lvs.py', 'wrap_long_lines_lvs.py', 'wrap_commit_message_lvs.py',
          'reflow_figures_lvs.py', 'make_session_figures_part1_lvs.py', 'make_session_figures_part2_lvs.py',
          'make_p3_stands_lvs.py', 'make_p4_stands_lvs.py', 'make_readme_values_lvs.py', 'reflow_markdown_lvs.py',
          'extract_my_result_lvs.py', 'archive_lvs.py'):
    add(PR + n, R / n)
add(PR + 'make_audits_file.sh.txt', R / 'make_audits_file.sh'); add(PR + 'make_final_inputs_lvs.sh.txt', R / 'make_final_inputs_lvs.sh')
for n in ('make_brief_open_lvs.py', 'make_brief_phase2_lvs.py', 'make_brief_phase3_lvs.py', 'make_brief_phase4_lvs.py'):
    add(PR + 'briefs/' + n, R / n)
for n in ('p2_stands.md', 'p3_stands.md', 'p4_stands.md'): add(PR + 'briefs/' + n, R / n)
add(PR + 'briefs/brief_phase1.md', IO / 'brief_lvs.md')
add(PR + 'briefs/brief_phase1_first_draft_not_sent.md', R / 'brief_lvs_draft1_unsent.md')
# changed 2026-12-13 after the stopped first commit attempt: its inputs folder was renamed and is staged; the inputs of
# the commit itself are written after the placement and are not staged
for d in sorted(SP.glob('lvs_inputs_phase*')) + sorted(SP.glob('lvs_inputs_commit_attempt_[0-9]*')):
    ph = d.name.replace('lvs_inputs_', '')
    for p in sorted(d.iterdir()):
        if not p.is_file(): continue
        if p.name == 'brief_lvs_%s.md' % ph: dst = 'briefs/brief_%s.md' % ph
        elif ph == 'phase4' and p.name == 'session_figures.txt': dst = 'briefs/session_figures_phase4.txt'
        elif ph == 'phase4' and p.name == 'my_failures.txt': dst = 'briefs/my_failures_to_phase4.txt'
        else: dst = 'briefs/%s/%s' % (ph, p.name)
        if dst.endswith(('.lean', '.olean', '.ilean', '.ndjson')): dst += '.txt'
        add(PR + dst, p)
for p in sorted(R.glob('subagent_handback_P*.txt')):
    add(PR + p.name.replace('subagent_handback_P', 'subagent_handback_phase'), p)
# 2026-12-13: three tools carried over from the previous round's folder that no command of this round invoked
# (handback_sentences.py, my_calls_since.py, make_listing_lvs.py) are no longer staged
# added 2026-12-13 (Phase 5): two further tools and the sources of the README and of the commit message
for n in ('review_not_quoted_lvs.py', 'wrap_message_lines_lvs.py'): add(PR + n, R / n)
# added 2026-12-13 after the stopped first commit attempt: the first version of the declaration-citation check, and the
# README and the failures list as first placed (the commit message as first placed is among that attempt's inputs)
add(OC + 'decl_cite_check_lvs_first_version_ascii_names_only.py', R / 'decl_cite_check_lvs_first_version_ascii_names_only.py')
FP = SP / 'lvs_stage_2/place/docs/m2_last_visit_support_arcs_evidence'
add(PR + 'briefs/commit_attempt_1/evidence_README_as_first_placed.md', FP / 'README.md')
add(PR + 'briefs/commit_attempt_1/my_failures_as_first_placed.txt', FP / 'process/my_failures.txt')
# the subagent's four logs as they stood after its sixth hand-back and the four files it wrote in the stopped attempt,
# copied by the session from the subagent's scratch folder (its own staging tree ends with Phase 5)
for n in ('clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt', 'c0_preflight.txt', 'c0_checks.py', 'c0_checks_out.txt', 'c0d_ls_files_others.txt'):
    add(PR + 'subagent_files_of_commit_attempt_1/' + n, SP / 'lvs_subagent_files_after_handback_6' / n)
# added 2026-12-13 after the stopped second commit attempt: the three texts as second placed (the commit message as
# second placed is among that attempt's inputs), and the subagent's files of that attempt, copied by the session
FP2 = SP / 'lvs_stage_3/place/docs/m2_last_visit_support_arcs_evidence'
add(PR + 'briefs/commit_attempt_2/evidence_README_as_second_placed.md', FP2 / 'README.md')
add(PR + 'briefs/commit_attempt_2/nanoda_README_as_second_placed.md', FP2 / 'nanoda/README.md')
add(PR + 'briefs/commit_attempt_2/my_failures_as_second_placed.txt', FP2 / 'process/my_failures.txt')
for n in ('clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt', 'c1_preflight.txt', 'c1_checks.py', 'c1_checks_out.txt', 'c1d_ls_files_others.txt'):
    add(PR + 'subagent_files_of_commit_attempt_2/' + n, SP / 'lvs_subagent_files_after_handback_7' / n)
# added 2026-12-13 after the stopped third commit attempt: the three texts as third placed (the commit message as
# third placed is among that attempt's inputs), and the subagent's files of that attempt, copied by the session
FP3 = SP / 'lvs_stage_4/place/docs/m2_last_visit_support_arcs_evidence'
add(PR + 'briefs/commit_attempt_3/evidence_README_as_third_placed.md', FP3 / 'README.md')
add(PR + 'briefs/commit_attempt_3/nanoda_README_as_third_placed.md', FP3 / 'nanoda/README.md')
add(PR + 'briefs/commit_attempt_3/my_failures_as_third_placed.txt', FP3 / 'process/my_failures.txt')
for n in ('clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt', 'c2_preflight.txt', 'c2_checks.py', 'c2_checks_out.txt', 'c2d_ls_files_others.txt'):
    add(PR + 'subagent_files_of_commit_attempt_3/' + n, SP / 'lvs_subagent_files_after_handback_8' / n)
# added 2026-12-13 after the stopped fourth commit attempt: the three texts as fourth placed (the commit message as
# fourth placed is among that attempt's inputs), and the subagent's files of that attempt, copied by the session
FP4 = SP / 'lvs_stage_5/place/docs/m2_last_visit_support_arcs_evidence'
add(PR + 'briefs/commit_attempt_4/evidence_README_as_fourth_placed.md', FP4 / 'README.md')
add(PR + 'briefs/commit_attempt_4/nanoda_README_as_fourth_placed.md', FP4 / 'nanoda/README.md')
add(PR + 'briefs/commit_attempt_4/my_failures_as_fourth_placed.txt', FP4 / 'process/my_failures.txt')
for n in ('clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt', 'c3_preflight.txt', 'c3_checks.py', 'c3_checks_out.txt', 'c3d_ls_files_others.txt'):
    add(PR + 'subagent_files_of_commit_attempt_4/' + n, SP / 'lvs_subagent_files_after_handback_9' / n)
# added 2026-12-13 after the stopped fifth commit attempt: the three texts as fifth placed (the commit message as
# fifth placed is among that attempt's inputs), and the subagent's files of that attempt, copied by the session
FP5 = SP / 'lvs_stage_6/place/docs/m2_last_visit_support_arcs_evidence'
add(PR + 'briefs/commit_attempt_5/evidence_README_as_fifth_placed.md', FP5 / 'README.md')
add(PR + 'briefs/commit_attempt_5/nanoda_README_as_fifth_placed.md', FP5 / 'nanoda/README.md')
add(PR + 'briefs/commit_attempt_5/my_failures_as_fifth_placed.txt', FP5 / 'process/my_failures.txt')
for n in ('clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt', 'c4_preflight.txt', 'c4_checks.py', 'c4_checks_out.txt', 'c4d_ls_files_others.txt'):
    add(PR + 'subagent_files_of_commit_attempt_5/' + n, SP / 'lvs_subagent_files_after_handback_10' / n)
# added 2026-12-13 after the stopped sixth commit attempt: the three texts as sixth placed (the commit message as
# sixth placed is among that attempt's inputs), and the subagent's files of that attempt, copied by the session
FP6 = SP / 'lvs_stage_7/place/docs/m2_last_visit_support_arcs_evidence'
add(PR + 'briefs/commit_attempt_6/evidence_README_as_sixth_placed.md', FP6 / 'README.md')
add(PR + 'briefs/commit_attempt_6/nanoda_README_as_sixth_placed.md', FP6 / 'nanoda/README.md')
add(PR + 'briefs/commit_attempt_6/my_failures_as_sixth_placed.txt', FP6 / 'process/my_failures.txt')
for n in ('clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt', 'c5_preflight.txt', 'c5_checks.py', 'c5_checks_out.txt', 'c5d_ls_files_others.txt'):
    add(PR + 'subagent_files_of_commit_attempt_6/' + n, SP / 'lvs_subagent_files_after_handback_11' / n)
# added 2026-12-13 after the stopped seventh commit attempt: the three texts as seventh placed (the commit message
# as seventh placed is among that attempt's inputs), and the subagent's files of that attempt, copied by the session
FP7 = SP / 'lvs_stage_8/place/docs/m2_last_visit_support_arcs_evidence'
add(PR + 'briefs/commit_attempt_7/evidence_README_as_seventh_placed.md', FP7 / 'README.md')
add(PR + 'briefs/commit_attempt_7/nanoda_README_as_seventh_placed.md', FP7 / 'nanoda/README.md')
add(PR + 'briefs/commit_attempt_7/my_failures_as_seventh_placed.txt', FP7 / 'process/my_failures.txt')
for n in ('clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt', 'c6_preflight.txt', 'c6_checks.py', 'c6_checks_out.txt', 'c6d_ls_files_others.txt'):
    add(PR + 'subagent_files_of_commit_attempt_7/' + n, SP / 'lvs' / n)
add(PR + 'evidence_README_draft_with_keys.md', R / 'evidence_README_DRAFT.md')
add(PR + 'commit_message_template_with_keys.txt', R / 'commit_message_TEMPLATE_FINAL.txt', 'optional')
add(PR + 'readme_later_items.txt', R / 'readme_later_items_FINAL.txt', 'optional')
add(PR + 'commit_message_values.txt', R / 'commit_message_values_FINAL.txt', 'optional')
add('README.md', X / 'evidence_README.md', 'optional')
dsts = [m[0] for m in M]; assert len(dsts) == len(set(dsts)), sorted(d for d in dsts if dsts.count(d) > 1)
open(out, 'w', encoding='utf-8').write(''.join('%s\t%s\t%s\n' % m for m in M))
print('map lines: %d | required %d (missing sources: %s) | optional %d (present now: %d)' % (
    len(M), sum(m[2] == 'required' for m in M), [m[0] for m in M if m[2] == 'required' and not os.path.isfile(m[1])],
    sum(m[2] == 'optional' for m in M), sum(m[2] == 'optional' and os.path.isfile(m[1]) for m in M)))
