#!/usr/bin/env python3
"""Orchestrator (kernel identities, empty-directory guard): build the staging tree of the files that the session hands
over for placement (at repository-relative paths under <dir>/place) and its manifest <dir>/MANIFEST.txt (sha256, size,
repository-relative path, source). Reads the scratchpad only; writes only <dir>. The tree is NOT made read-only.
Usage: python3 -I stage_kie.py <new staging dir>      (the directory must not exist)
       python3 -I stage_kie.py --list-only            (prints the map and marks sources that are not written yet)"""
import hashlib, os, re, sys
SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
list_only = '--list-only' in sys.argv
out = None if list_only else sys.argv[1]
EV = 'docs/m2_kernel_identities_empty_directory_guard_evidence/'
OC, PR = EV + 'orchestrator_checks/', EV + 'process/'
RK, FI, SI = 'review_kie/', 'kie_final/final/', 'kie_final/stage_inputs/'
M = [
    (EV + 'README.md', FI + 'evidence_README.md'),
    (OC + 'baseline_out.txt', RK + 'baseline_out.txt'),
    (OC + 'tracked.sha256', 'baseline_kie/tracked.sha256'),
    (OC + 'archives_tracked.sha256', 'baseline_kie/archives_tracked.sha256'),
    (OC + 'untracked_list_digest.txt', 'kie_orch_checks/untracked_list_digest.txt'),
    (OC + 'check_at_launch_output.txt', RK + 'check_pre_at_launch.txt'),
    (OC + 'check_after_phase1_output.txt', RK + 'check_pre_after_P1.txt'),
    (OC + 'check_after_phase2_output.txt', RK + 'check_pre_after_P2.txt'),
    (OC + 'check_after_phase3_output.txt', RK + 'check_pre_after_P3.txt'),
    (OC + 'check_after_phase4_output.txt', RK + 'check_pre_after_P4.txt'),
    (OC + 'check_before_final_placement_output.txt', SI + 'check_before_final_placement_output.txt'),
    (OC + 'thirteen_outputs_check.py', RK + 'thirteen_outputs_check.py'),
    (OC + 'thirteen_outputs_check_output.txt', RK + 'thirteen_outputs_check_output.txt'),
    (OC + 'my_stream_check.py', RK + 'my_stream_check.py'),
    (OC + 'my_stream_check_output.txt', RK + 'my_stream_check_output_v2.txt'),
    (OC + 'production_run_writes_check.sh.txt', RK + 'production_run_writes_check.sh'),
    (OC + 'production_run_writes_check_output.txt', RK + 'production_run_writes_check_output.txt'),
    (OC + 'my_guard_spot.py', RK + 'my_guard_spot.py'),
    (OC + 'my_guard_spot_output_v1.txt', RK + 'my_guard_spot_output_v1.txt'),
    (OC + 'my_guard_spot_output_v2.txt', RK + 'my_guard_spot_output_v2.txt'),
    (OC + 'pathconf_probe_record.txt', 'kie_orch_checks/pathconf_probe_record.txt'),
    (OC + 'pathconf_key_check_output.txt', 'kie_orch_checks/pathconf_key_check_output.txt'),
    (OC + 'my_placed_diff_verify_parity.txt', 'kie_orch_checks/my_placed_diff_verify_parity.txt'),
    (OC + 'my_placed_diff_KernelAudit.txt', 'kie_orch_checks/my_placed_diff_KernelAudit.txt'),
    (OC + 'no_eval_check.sh.txt', RK + 'no_eval_check.sh'),
    (OC + 'no_eval_check_output.txt', 'kie_orch_checks/no_eval_check_output.txt'),
    (OC + 'session_commands_check.py', RK + 'session_commands_check.py'),
    (OC + 'session_commands_check_output.txt', SI + 'session_commands_check_output.txt'),
    (OC + 'copied_scripts_check.py', RK + 'copied_scripts_check.py'),
    (OC + 'copied_scripts_check_output.txt', SI + 'copied_scripts_check_output.txt'),
    (PR + 'extract_commission.py', RK + 'extract_commission.py'),
    (PR + 'compose_verbatim.py', RK + 'compose_verbatim.py'),
    (PR + 'header_template_kie.md', RK + 'header_template_kie.md'),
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
    (PR + 'bash_timeline.py', RK + 'bash_timeline.py'),
    (PR + 'my_errors.py', RK + 'my_errors.py'),
    (PR + 'my_commands.py', RK + 'my_commands.py'),
    (PR + 'baseline_script.sh.txt', RK + 'baseline.sh'),
    (PR + 'check_script.sh.txt', RK + 'check.sh'),
    (PR + 'stage_kie.py', RK + 'stage_kie.py'),
    (PR + 'make_stage_inputs.sh.txt', RK + 'make_stage_inputs.sh'),
    (PR + 'readme_names_check.py', RK + 'readme_names_check.py'),
    (PR + 'session_review_of_main_text_v1.txt', 'kie_inputs_phase3/session_review_of_main_text_v1.txt'),
    (PR + 'session_review_of_main_text_v2.txt', 'kie_inputs_phase4/session_review_of_main_text_v2.txt'),
    (PR + 'session_decisions_on_readings.txt', SI + 'session_decisions_on_readings.txt'),
    (PR + 'commit_message.txt', FI + 'commit_message.txt'),
    (PR + 'briefs/brief_phase1.md', 'kie_inputs_open/brief_kie.md'),
    (PR + 'briefs/brief_phase2.md', 'kie_inputs_phase2/brief_kie_phase2.md'),
    (PR + 'briefs/my_failures_to_phase2.txt', 'kie_inputs_phase2/my_failures.txt'),
    (PR + 'briefs/brief_phase3.md', 'kie_inputs_phase3/brief_kie_phase3.md'),
    (PR + 'briefs/my_failures_to_phase3.txt', 'kie_inputs_phase3/my_failures.txt'),
    (PR + 'briefs/session_tree_plan_phase3.txt', 'kie_inputs_phase3/session_tree_plan.txt'),
    (PR + 'briefs/brief_phase4.md', 'kie_inputs_phase4/brief_kie_phase4.md'),
    (PR + 'briefs/my_failures_to_phase4.txt', 'kie_inputs_phase4/my_failures.txt'),
    (PR + 'briefs/brief_phase5.md', 'kie_inputs_phase5/brief_kie_phase5.md'),
    (PR + 'briefs/my_failures_to_phase5.txt', 'kie_inputs_phase5/my_failures.txt'),
    (PR + 'session_text_versions/first_versions/evidence_README.md', 'kie_final/v1/evidence_README.md'),
    (PR + 'session_text_versions/first_versions/commit_message.txt', 'kie_final/v1/commit_message.txt'),
    (PR + 'session_text_versions/changes_first_to_second.txt', 'kie_final/v2/changes_v1_to_v2.txt'),
]
# a third version of the README exists only if the second reading led to changes (the commit message's second
# version is its last, so it is not repeated among the earlier versions)
if os.path.isdir(SP + '/kie_final/v3'):
    M += [
        (PR + 'session_text_versions/second_versions/evidence_README.md', 'kie_final/v2/evidence_README.md'),
        (PR + 'session_text_versions/changes_second_to_third.txt', 'kie_final/v3/changes_v2_to_v3.txt'),
    ]
OK = re.compile(r'^docs/m2_kernel_identities_empty_directory_guard_evidence/[A-Za-z0-9_./-]+$')
BAD_EXT = ('.lean', '.olean', '.ilean', '.ndjson')
dsts = [d for d, _ in M]
assert len(set(dsts)) == len(dsts)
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
