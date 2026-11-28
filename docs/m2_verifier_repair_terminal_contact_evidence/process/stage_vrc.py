#!/usr/bin/env python3
"""Orchestrator (verifier repairs and terminal contact): build the staging tree of the files that the session places
(at repository-relative paths under <dir>/place) and its manifest <dir>/MANIFEST.txt (sha256, size,
repository-relative path, source). Reads the scratchpad only; writes only <dir>. The tree is NOT made read-only.
Usage: python3 -I stage_vrc.py <new staging dir> [--list-only]     (the directory must not exist)"""
import hashlib, os, re, sys
SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
out = sys.argv[1]
list_only = '--list-only' in sys.argv
EV = 'docs/m2_verifier_repair_terminal_contact_evidence/'
OC, PR = EV + 'orchestrator_checks/', EV + 'process/'
M = [
    (EV + 'README.md', 'vrc_final/v2/evidence_README.md'),
    (OC + 'baseline_out.txt', 'review_vrc/baseline_out.txt'),
    (OC + 'tracked.sha256', 'baseline_vrc/tracked.sha256'),
    (OC + 'archives_tracked.sha256', 'baseline_vrc/archives_tracked.sha256'),
    (OC + 'untracked_list_digest.txt', 'vrc_orch_checks/untracked_list_digest.txt'),
    (OC + 'check_at_launch_output.txt', 'review_vrc/check_pre_at_launch.txt'),
    (OC + 'check_after_phase1_output.txt', 'review_vrc/check_pre_after_P1.txt'),
    (OC + 'check_after_phase2_output.txt', 'review_vrc/check_pre_after_P2.txt'),
    (OC + 'check_after_phase3_output.txt', 'review_vrc/check_pre_after_P3.txt'),
    (OC + 'check_after_phase4_output.txt', 'review_vrc/check_pre_after_P4.txt'),
    (OC + 'check_after_phase5_output.txt', 'review_vrc/check_pre_after_P5.txt'),
    (OC + 'check_before_final_placement_output.txt', 'vrc_final/stage_inputs/check_before_final_placement_output.txt'),
    (OC + 'thirteen_outputs_check.py', 'review_vrc/thirteen_outputs_check.py'),
    (OC + 'thirteen_outputs_check_output.txt', 'vrc_orch_checks/thirteen_outputs_check_output.txt'),
    (OC + 'reserved_directories_check_output.txt', 'vrc_orch_checks/reserved_directories_check_output.txt'),
    (OC + 'make_v2_verifier.py', 'review_vrc/make_v2_verifier.py'),
    (OC + 'diff_v1_to_v2.txt', 'vrc_inputs_phase2/diff_v1_to_v2.txt'),
    (OC + 'my_diff_v1.txt', 'review_vrc/my_diff_v1.txt'),
    (OC + 'cite_check_vrc.py', 'review_vrc/cite_check_vrc.py'),
    (OC + 'cite_check_pass1_output.txt', 'vrc_orch_checks/cite_check_pass1_output.txt'),
    (OC + 'cite_check_main_v1_output.txt', 'vrc_orch_checks/cite_check_main_v1_output.txt'),
    (OC + 'cite_check_main_v2_output.txt', 'vrc_orch_checks/cite_check_main_v2_output.txt'),
    (PR + 'extract_commission.py', 'review_vrc/extract_commission.py'),
    (PR + 'compose_verbatim.py', 'review_vrc/compose_verbatim.py'),
    (PR + 'header_template_vrc.md', 'review_vrc/header_template_vrc.md'),
    (PR + 'messages_to_subagent.txt', 'vrc_final/stage_inputs/messages_to_subagent.txt'),
    (PR + 'orchestrator_clock.txt', 'vrc_final/stage_inputs/orchestrator_clock_snapshot.txt'),
    (PR + 'orchestrator_transcript_audits.txt', 'vrc_final/stage_inputs/orchestrator_transcript_audits.txt'),
    (PR + 'audit_phase.py', 'review_vrc/audit_phase.py'),
    (PR + 'paths_touched.py', 'review_vrc/paths_touched.py'),
    (PR + 'relative_paths.py', 'review_vrc/relative_paths.py'),
    (PR + 'multi_call_messages.py', 'review_vrc/multi_call_messages.py'),
    (PR + 'make_audits_file.sh.txt', 'review_vrc/make_audits_file.sh'),
    (PR + 'make_audits_all.sh.txt', 'review_vrc/make_audits_all.sh'),
    (PR + 'my_errors.py', 'review_vrc/my_errors.py'),
    (PR + 'extract_sent.py', 'review_vrc/extract_sent.py'),
    (PR + 'baseline_script.sh.txt', 'review_vrc/baseline.sh'),
    (PR + 'check_script.sh.txt', 'review_vrc/check.sh'),
    (PR + 'stage_vrc.py', 'review_vrc/stage_vrc.py'),
    (PR + 'orchestrator_note_paper.md', 'review_vrc/orchestrator_note_paper.md'),
    (PR + 'session_review_of_main_text_v1.txt', 'review_vrc/session_review_of_main_text_v1.txt'),
    (PR + 'session_decisions_on_readings.txt', 'review_vrc/session_decisions_on_readings.txt'),
    (PR + 'commit_message.txt', 'vrc_final/v2/commit_message.txt'),
    (PR + 'briefs/brief_phase1.md', 'vrc_inputs_open/brief_vrc.md'),
    (PR + 'briefs/brief_phase2.md', 'vrc_inputs_phase2/brief_vrc_phase2.md'),
    (PR + 'briefs/brief_phase3.md', 'vrc_inputs_phase3/brief_vrc_phase3.md'),
    (PR + 'briefs/brief_phase4.md', 'vrc_inputs_phase4/brief_vrc_phase4.md'),
    (PR + 'briefs/my_failures_to_phase4.txt', 'vrc_inputs_phase4/my_failures.txt'),
    (PR + 'briefs/brief_phase5.md', 'vrc_inputs_phase5/brief_vrc_phase5.md'),
    (PR + 'briefs/my_failures_to_phase5.txt', 'vrc_inputs_phase5/my_failures.txt'),
    (PR + 'briefs/brief_phase6.md', 'vrc_inputs_phase6/brief_vrc_phase6.md'),
    (PR + 'briefs/my_failures_to_phase6.txt', 'vrc_inputs_phase6/my_failures.txt'),
    (PR + 'session_text_versions/first_versions/evidence_README.md', 'vrc_final/v1/evidence_README.md'),
    (PR + 'session_text_versions/first_versions/commit_message.txt', 'vrc_final/v1/commit_message.txt'),
    (PR + 'session_text_versions/changes_first_to_second.txt', 'vrc_final/v2/changes_v1_to_v2.txt'),
]
OK = re.compile(r'^docs/m2_verifier_repair_terminal_contact_evidence/[A-Za-z0-9_./-]+$')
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
