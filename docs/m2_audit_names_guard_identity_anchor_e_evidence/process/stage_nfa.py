#!/usr/bin/env python3
"""Orchestrator (audit names, guard identity, anchor E): build the staging tree of the files that the session places
(at repository-relative paths under <dir>/place) and its manifest <dir>/MANIFEST.txt (sha256, size,
repository-relative path, source). Reads the scratchpad only; writes only <dir>. The tree is NOT made read-only.
Usage: python3 -I stage_nfa.py <new staging dir> [--list-only]     (the directory must not exist)"""
import hashlib, os, re, sys
SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
out = sys.argv[1]
list_only = '--list-only' in sys.argv
EV = 'docs/m2_audit_names_guard_identity_anchor_e_evidence/'
OC, PR = EV + 'orchestrator_checks/', EV + 'process/'
M = [
    (EV + 'README.md', 'nfa_final/final/evidence_README.md'),
    (OC + 'baseline_out.txt', 'review_nfa/baseline_out.txt'),
    (OC + 'tracked.sha256', 'baseline_nfa/tracked.sha256'),
    (OC + 'archives_tracked.sha256', 'baseline_nfa/archives_tracked.sha256'),
    (OC + 'untracked_list_digest.txt', 'nfa_orch_checks/untracked_list_digest.txt'),
    (OC + 'check_at_launch_output.txt', 'review_nfa/check_pre_at_launch.txt'),
    (OC + 'check_after_phase1_output.txt', 'review_nfa/check_pre_after_P1.txt'),
    (OC + 'check_after_phase2_output.txt', 'review_nfa/check_pre_after_P2.txt'),
    (OC + 'check_after_phase3_output.txt', 'review_nfa/check_pre_after_P3.txt'),
    (OC + 'check_after_phase4_output.txt', 'review_nfa/check_pre_after_P4.txt'),
    (OC + 'check_before_final_placement_output.txt', 'nfa_final/stage_inputs_2/check_before_final_placement_output.txt'),
    (OC + 'thirteen_outputs_check.py', 'review_nfa/thirteen_outputs_check.py'),
    (OC + 'thirteen_outputs_check_output.txt', 'nfa_orch_checks/thirteen_outputs_check_output.txt'),
    (OC + 'my_diff_v1.txt', 'review_nfa/my_diff_v1.txt'),
    (OC + 'expected_report_after_edit_v2.md.sha256', 'nfa_orch_checks/expected_report_after_edit_v2.md.sha256'),
    (OC + 'cite_check_prev_report.py', 'review_nfa/cite_check_prev_report.py'),
    (OC + 'cite_check_edited_report_output.txt', 'nfa_orch_checks/cite_check_edited_report_output.txt'),
    (OC + 'production_run_writes_check.sh.txt', 'review_nfa/production_run_writes_check.sh'),
    (OC + 'production_run_writes_check_output.txt', 'nfa_orch_checks/production_run_writes_check_output.txt'),
    (OC + 'copied_scripts_check.py', 'review_nfa/copied_scripts_check.py'),
    (OC + 'copied_scripts_check_output.txt', 'nfa_orch_checks/copied_scripts_check_output.txt'),
    (PR + 'extract_commission.py', 'review_nfa/extract_commission.py'),
    (PR + 'compose_verbatim.py', 'review_nfa/compose_verbatim.py'),
    (PR + 'header_template_nfa.md', 'review_nfa/header_template_nfa.md'),
    (PR + 'messages_to_subagent.txt', 'nfa_final/stage_inputs_2/messages_to_subagent.txt'),
    (PR + 'orchestrator_clock.txt', 'nfa_final/stage_inputs_2/orchestrator_clock_snapshot.txt'),
    (PR + 'orchestrator_transcript_audits.txt', 'nfa_final/stage_inputs_2/orchestrator_transcript_audits.txt'),
    (PR + 'audit_phase.py', 'review_nfa/audit_phase.py'),
    (PR + 'paths_touched.py', 'review_nfa/paths_touched.py'),
    (PR + 'relative_paths.py', 'review_nfa/relative_paths.py'),
    (PR + 'multi_call_messages.py', 'review_nfa/multi_call_messages.py'),
    (PR + 'make_audits_file.sh.txt', 'review_nfa/make_audits_file.sh'),
    (PR + 'make_audits_all.sh.txt', 'review_nfa/make_audits_all.sh'),
    (PR + 'my_errors.py', 'review_nfa/my_errors.py'),
    (PR + 'extract_sent.py', 'review_nfa/extract_sent.py'),
    (PR + 'baseline_script.sh.txt', 'review_nfa/baseline.sh'),
    (PR + 'check_script.sh.txt', 'review_nfa/check.sh'),
    (PR + 'stage_nfa.py', 'review_nfa/stage_nfa.py'),
    (PR + 'build_texts_v2.py', 'review_nfa/build_texts_v2.py'),
    (PR + 'proposed_B5_B7.md', 'nfa_inputs_open/proposed_B5_B7.md'),
    (PR + 'final_B5_B7.md', 'nfa_inputs_phase2/final_B5_B7.md'),
    (PR + 'final_B5_B7_v2.md', 'nfa_inputs_phase3/final_B5_B7_v2.md'),
    (PR + 'session_review_of_main_text_v1.txt', 'review_nfa/session_review_of_main_text_v1.txt'),
    (PR + 'session_review_of_main_text_v2.txt', 'nfa_inputs_phase4/session_review_of_main_text_v2.txt'),
    (PR + 'session_decisions_on_readings.txt', 'nfa_final/stage_inputs_2/session_decisions_on_readings.txt'),
    (PR + 'commit_message.txt', 'nfa_final/final/commit_message.txt'),
    (PR + 'briefs/brief_phase1.md', 'nfa_inputs_open/brief_nfa.md'),
    (PR + 'briefs/brief_phase2.md', 'nfa_inputs_phase2/brief_nfa_phase2.md'),
    (PR + 'briefs/my_failures_to_phase2.txt', 'nfa_inputs_phase2/my_failures.txt'),
    (PR + 'briefs/brief_phase3.md', 'nfa_inputs_phase3/brief_nfa_phase3.md'),
    (PR + 'briefs/my_failures_to_phase3.txt', 'nfa_inputs_phase3/my_failures.txt'),
    (PR + 'briefs/brief_phase4.md', 'nfa_inputs_phase4/brief_nfa_phase4.md'),
    (PR + 'briefs/my_failures_to_phase4.txt', 'nfa_inputs_phase4/my_failures.txt'),
    (PR + 'briefs/brief_phase5.md', 'nfa_inputs_phase5/brief_nfa_phase5.md'),
    (PR + 'briefs/my_failures_to_phase5.txt', 'nfa_inputs_phase5/my_failures.txt'),
    (PR + 'briefs/brief_phase5_second_part.md', 'nfa_inputs_phase5b/brief_nfa_phase5b.md'),
    (PR + 'briefs/my_failures_to_phase5_second_part.txt', 'nfa_inputs_phase5b/my_failures.txt'),
    (PR + 'session_text_versions/first_versions/evidence_README.md', 'nfa_final/v1/evidence_README.md'),
    (PR + 'session_text_versions/first_versions/commit_message.txt', 'nfa_final/v1/commit_message.txt'),
    (PR + 'session_text_versions/changes_first_to_second.txt', 'nfa_final/v2/changes_v1_to_v2.txt'),
]
# a third version of the two texts exists only if the second reading led to changes
if os.path.isdir(SP + '/nfa_final/v3'):
    M += [
        (PR + 'session_text_versions/second_versions/evidence_README.md', 'nfa_final/v2/evidence_README.md'),
        (PR + 'session_text_versions/second_versions/commit_message.txt', 'nfa_final/v2/commit_message.txt'),
        (PR + 'session_text_versions/changes_second_to_third.txt', 'nfa_final/v3/changes_v2_to_v3.txt'),
        (PR + 'build_texts_v3.py', 'review_nfa/build_texts_v3.py'),
    ]
# a fourth version of the README exists only if the check of the third versions led to changes
if os.path.isdir(SP + '/nfa_final/v4'):
    M += [
        (PR + 'session_text_versions/third_versions/evidence_README.md', 'nfa_final/v3/evidence_README.md'),
        (PR + 'session_text_versions/changes_third_to_fourth.txt', 'nfa_final/v4/changes_v3_to_v4.txt'),
        (PR + 'build_texts_v4.py', 'review_nfa/build_texts_v4.py'),
    ]
OK = re.compile(r'^docs/m2_audit_names_guard_identity_anchor_e_evidence/[A-Za-z0-9_./-]+$')
BAD_EXT = ('.lean', '.olean', '.ilean', '.ndjson')
dsts = [d for d, _ in M]
assert len(set(dsts)) == len(dsts)
for d in dsts:
    assert OK.match(d) and not d.endswith(BAD_EXT) and '..' not in d, d
if list_only:
    for d, s in M:
        print('%s  <-  SP/%s%s' % (d, s, '' if os.path.exists(SP + '/' + s) else '   (not written yet)'))
    print('# total: %d' % len(M))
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
