#!/usr/bin/env python3
"""Orchestrator (plateau mask arcs and slide failure): build the staging tree of the files that the session hands over
for placement (at repository-relative paths under <dir>/place) and its manifest <dir>/MANIFEST.txt (sha256, size,
repository-relative path, source). Reads the scratchpad only; writes only <dir>. The tree is NOT made read-only.
Usage: python3 -I stage_psf.py <new staging dir> <final texts dir> <stage inputs dir>   (the staging dir must not exist)
       python3 -I stage_psf.py --list-only <final texts dir> <stage inputs dir>         (prints the map and marks sources that are not written yet)
<final texts dir> and <stage inputs dir> are given relative to the scratchpad (for example psf_final/final_1 and
psf_final/stage_inputs_1)."""
import hashlib, os, re, sys
SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
list_only = sys.argv[1] == '--list-only'
out = None if list_only else sys.argv[1]
FI, SI = sys.argv[2].rstrip('/') + '/', sys.argv[3].rstrip('/') + '/'
EV = 'docs/m2_plateau_mask_arcs_slide_failure_evidence/'
OC, PR = EV + 'orchestrator_checks/', EV + 'process/'
RK, OK_ = 'review_psf/', 'psf_orch_checks/'
M = [
    (EV + 'README.md', FI + 'evidence_README.md'),
    # the preservation baseline and the state checks
    (OC + 'baseline_out.txt', RK + 'baseline_out.txt'),
    (OC + 'tracked.sha256', 'baseline_psf/tracked.sha256'),
    (OC + 'archives_tracked.sha256', 'baseline_psf/archives_tracked.sha256'),
    (OC + 'untracked_list_digest.txt', OK_ + 'untracked_list_digest.txt'),
    (OC + 'check_at_launch_output.txt', RK + 'check_pre_at_launch.txt'),
    (OC + 'check_after_phase1_output.txt', RK + 'check_pre_after_P1.txt'),
    (OC + 'check_after_phase2_output.txt', RK + 'check_pre_after_P2.txt'),
    (OC + 'check_after_phase2b_output.txt', RK + 'check_pre_after_P2b.txt'),
    (OC + 'check_after_phase2c_output.txt', RK + 'check_pre_after_P2c.txt'),
    (OC + 'check_after_phase3_output.txt', RK + 'check_pre_after_P3.txt'),
    (OC + 'check_after_phase4_output.txt', RK + 'check_pre_after_P4.txt'),
    (OC + 'check_after_phase5_output.txt', RK + 'check_pre_after_P5.txt'),
    (OC + 'check_after_phase6_output.txt', RK + 'check_pre_after_P6.txt'),
    (OC + 'check_before_final_placement_output.txt', SI + 'check_before_final_placement_output.txt'),
    (OC + 'ev_files_after_phase3.sha256', RK + 'ev_files_after_phase3.sha256'),
    # the statements: fixed targets, conformance, reading
    (OC + 'targets_fixed.lean.txt', 'psf_inputs_open/targets_fixed.lean'),
    (OC + 'targets_fixed_out.txt', 'psf_inputs_open/targets_fixed_out.txt'),
    (OC + 'make_conform_orch.py', RK + 'make_conform_orch.py'),
    (OC + 'conform_orch.lean.txt', RK + 'conform_orch.lean'),
    (OC + 'conform_orch_out.txt', RK + 'conform_orch_out.txt'),
    (OC + 'pp_compare.py', RK + 'pp_compare.py'),
    (OC + 'pp_compare_output.txt', RK + 'pp_compare_output.txt'),
    (OC + 'signatures_vs_targets.py', RK + 'signatures_vs_targets.py'),
    (OC + 'signatures_vs_targets_output.txt', RK + 'signatures_vs_targets_output.txt'),
    (OC + 'where_defined.py', RK + 'where_defined.py'),
    (OC + 'where_defined_output.txt', RK + 'where_defined_output.txt'),
    (OC + 'lean_files_no_replay.txt', RK + 'lean_files_no_replay.txt'),
    # the session's samples of the focused driver's checker
    (OC + 'my_checker_sample.py', RK + 'my_checker_sample.py'),
    (OC + 'my_checker_sample_output_v1.txt', RK + 'my_checker_sample_output_v1.txt'),
    (OC + 'my_checker_sample_v2.py', RK + 'my_checker_sample_v2.py'),
    (OC + 'my_checker_sample_output_v2.txt', RK + 'my_checker_sample_output_v2.txt'),
    (OC + 'my_checker_sample_v3.py', RK + 'my_checker_sample_v3.py'),
    (OC + 'my_checker_sample_output_v3.txt', RK + 'my_checker_sample_output_v3.txt'),
    (OC + 'my_run_of_checker_on_record.txt', RK + 'my_run_of_checker_on_record.txt'),
    (OC + 'my_diff_check_outputs_v1_to_v2.txt', RK + 'my_diff_check_outputs_v1_to_v2.txt'),
    (OC + 'my_diff_check_outputs_v2_to_v3.txt', RK + 'my_diff_check_outputs_v2_to_v3.txt'),
    (OC + 'my_diff_shell_v1_to_final.txt', RK + 'my_diff_shell_v1_to_final.txt'),
    # the report's text: the session's mechanical check of its quoted blocks and tables
    (OC + 'main_text_check.py', RK + 'main_text_check.py'),
    (OC + 'main_text_check_output.txt', SI + 'main_text_check_output.txt'),
    # the runs of record
    (OC + 'fourteen_outputs_check.py', RK + 'fourteen_outputs_check.py'),
    (OC + 'fourteen_outputs_check_output.txt', RK + 'fourteen_outputs_check_output.txt'),
    (OC + 'production_run_writes_check.sh.txt', RK + 'production_run_writes_check.sh'),
    (OC + 'production_run_writes_check_output.txt', RK + 'production_run_writes_check_output.txt'),
    # no stage evaluation; the session's own commands
    (OC + 'no_eval_check.sh.txt', RK + 'no_eval_check.sh'),
    (OC + 'no_eval_check_output.txt', RK + 'no_eval_check_output.txt'),
    (OC + 'no_eval_check_before_placement_output.txt', SI + 'no_eval_check_output.txt'),
    (OC + 'session_commands_check.py', RK + 'session_commands_check.py'),
    (OC + 'session_commands_check_output.txt', SI + 'session_commands_check_output.txt'),
    # how the work went: the session's files
    (PR + 'extract_commission.py', RK + 'extract_commission.py'),
    (PR + 'extract_commission_rerun_output.txt', SI + 'extract_commission_rerun_output.txt'),
    (PR + 'compose_verbatim.py', RK + 'compose_verbatim.py'),
    (PR + 'header_template_psf.md', RK + 'header_template_psf.md'),
    (PR + 'messages_to_subagent.txt', SI + 'messages_to_subagent.txt'),
    (PR + 'extract_sent.py', RK + 'extract_sent.py'),
    (PR + 'find_send_stamp.py', RK + 'find_send_stamp.py'),
    (PR + 'orchestrator_clock.txt', SI + 'orchestrator_clock_snapshot.txt'),
    (PR + 'orchestrator_transcript_audits.txt', SI + 'orchestrator_transcript_audits.txt'),
    (PR + 'audit_phase.py', RK + 'audit_phase.py'),
    (PR + 'paths_touched.py', RK + 'paths_touched.py'),
    (PR + 'relative_paths.py', RK + 'relative_paths.py'),
    (PR + 'multi_call_messages.py', RK + 'multi_call_messages.py'),
    (PR + 'make_audits_file.sh.txt', RK + 'make_audits_file.sh'),
    (PR + 'make_audits_all.sh.txt', RK + 'make_audits_all.sh'),
    (PR + 'show_hits.py', RK + 'show_hits.py'),
    (PR + 'find_hits.py', RK + 'find_hits.py'),
    (PR + 'bash_timeline.py', RK + 'bash_timeline.py'),
    (PR + 'my_errors.py', RK + 'my_errors.py'),
    (PR + 'my_commands.py', RK + 'my_commands.py'),
    (PR + 'baseline_script.sh.txt', RK + 'baseline.sh'),
    (PR + 'check_script.sh.txt', RK + 'check.sh'),
    (PR + 'clock_script.sh.txt', RK + 'clock.sh'),
    (PR + 'stage_psf.py', RK + 'stage_psf.py'),
    (PR + 'make_stage_inputs.sh.txt', RK + 'make_stage_inputs.sh'),
    (PR + 'verify_tree_psf.py', RK + 'verify_tree_psf.py'),
    (PR + 'verify_commit_psf.py', RK + 'verify_commit_psf.py'),
    (PR + 'my_failures.txt', SI + 'my_failures.txt'),
    (PR + 'session_decisions_on_readings.txt', SI + 'session_decisions_on_readings.txt'),
    (PR + 'commit_message.txt', FI + 'commit_message.txt'),
    (PR + 'briefs/brief_phase1.md', 'psf_inputs_open/brief_psf.md'),
    (PR + 'briefs/brief_phase2.md', 'psf_inputs_phase2/brief_psf_phase2.md'),
    (PR + 'briefs/brief_phase2b.md', 'psf_inputs_phase2b/brief_psf_phase2b.md'),
    (PR + 'briefs/brief_phase2c.md', 'psf_inputs_phase2c/brief_psf_phase2c.md'),
    (PR + 'briefs/brief_phase3.md', 'psf_inputs_phase3/brief_psf_phase3.md'),
    (PR + 'briefs/brief_phase4.md', 'psf_inputs_phase4/brief_psf_phase4.md'),
    (PR + 'briefs/session_figures_phase4.txt', 'psf_inputs_phase4/session_figures.txt'),
    (PR + 'briefs/my_failures_to_phase4.txt', 'psf_inputs_phase4/my_failures.txt'),
]
# later briefs, readings and text versions exist only once they are written: every file of these folders is taken
for folder, dest in (('psf_inputs_phase5', PR + 'briefs/phase5/'), ('psf_inputs_phase6', PR + 'briefs/phase6/'),
                     ('psf_inputs_phase6b', PR + 'briefs/phase6b/'),
                     ('psf_inputs_commit', PR + 'briefs/commit/'), ('psf_final/earlier_versions', PR + 'session_text_versions/')):
    base = os.path.join(SP, folder)
    if os.path.isdir(base):
        for dp, dn, fn in sorted(os.walk(base)):
            for f in sorted(fn):
                rel = os.path.relpath(os.path.join(dp, f), base)
                M.append((dest + rel, folder + '/' + rel))
# the nanoda evidence tree, staged by stage_nanoda.py
NB = os.path.join(SP, 'psf_orch_evidence/nanoda')
for dp, dn, fn in sorted(os.walk(NB)):
    for f in sorted(fn):
        rel = os.path.relpath(os.path.join(dp, f), NB)
        M.append((EV + 'nanoda/' + rel, 'psf_orch_evidence/nanoda/' + rel))
OK = re.compile(r'^docs/m2_plateau_mask_arcs_slide_failure_evidence/[A-Za-z0-9_./-]+$')
BAD_EXT = ('.lean', '.olean', '.ilean', '.ndjson')
dsts = [d for d, _ in M]
assert len(set(dsts)) == len(dsts), [d for d in dsts if dsts.count(d) > 1][:5]
for d in dsts:
    assert OK.match(d) and not d.endswith(BAD_EXT) and '..' not in d, d
if list_only:
    for d, s in M:
        print('%s  <-  SP/%s%s' % (d, s, '' if os.path.exists(SP + '/' + s) else '   (not written yet)'))
    print('# total: %d | not written yet: %d' % (len(M), sum(1 for _, s in M if not os.path.exists(SP + '/' + s))))
    sys.exit(0)
assert not os.path.exists(out), 'exists: ' + out
rows = []
for d, s in M:
    src = SP + '/' + s
    assert os.path.isfile(src) and not os.path.islink(src), src
    data = open(src, 'rb').read()
    p = os.path.join(out, 'place', d)
    os.makedirs(os.path.dirname(p), mode=0o755, exist_ok=True)
    with open(p, 'xb') as f:
        f.write(data)
    os.chmod(p, 0o644)
    rows.append((hashlib.sha256(data).hexdigest(), len(data), d, s))
for dp, dn, fn in os.walk(os.path.join(out, 'place')):
    os.chmod(dp, 0o755)
text = ''.join('%s  %d  %s  <-  SP/%s\n' % r for r in rows)
open(os.path.join(out, 'MANIFEST.txt'), 'x', encoding='utf-8').write(text)
print('staged: %d files, %d bytes (%d of them empty); manifest sha256 %s' % (
    len(rows), sum(r[1] for r in rows), sum(1 for r in rows if r[1] == 0), hashlib.sha256(text.encode()).hexdigest()))
