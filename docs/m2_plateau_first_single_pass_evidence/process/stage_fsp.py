#!/usr/bin/env python3
"""Orchestrator (plateau first single pass): build the staging tree of the files that the session places (at
repository-relative paths under <dir>/place) and its manifest <dir>/MANIFEST.txt (sha256, size, repository-relative
path, source). Reads the scratchpad only; writes only <dir>.
Usage: python3 -I stage_fsp.py <new staging dir> [--list-only]     (the directory must not exist)"""
import hashlib, os, re, sys
SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
out = sys.argv[1]
list_only = '--list-only' in sys.argv
EV = 'docs/m2_plateau_first_single_pass_evidence/'
M = [
    ('docs/m2_plateau_first_single_pass_report.md', 'fsp_final/main_text_final.md'),
    (EV + 'README.md', 'fsp_final/evidence_README.md'),
    (EV + 'nanoda/README.md', 'fsp_final/nanoda_README.md'),
    (EV + 'orchestrator_checks/targets_fixed.lean.txt', 'review_fsp/targets_fixed.lean'),
    (EV + 'orchestrator_checks/targets_fixed_out.txt', 'review_fsp/targets_fixed_out.txt'),
    (EV + 'orchestrator_checks/make_conform_orch.py', 'review_fsp/make_conform_orch.py'),
    (EV + 'orchestrator_checks/conform_orch.lean.txt', 'review_fsp/conform_orch.lean'),
    (EV + 'orchestrator_checks/conform_orch_out.txt', 'review_fsp/conform_orch_out.txt'),
    (EV + 'orchestrator_checks/check_after_phase1_output.txt', 'review_fsp/check_pre_after_P1.txt'),
    (EV + 'orchestrator_checks/check_after_phase2_output.txt', 'review_fsp/check_pre_after_P2.txt'),
    (EV + 'orchestrator_checks/check_before_final_placement_output.txt', 'fsp_final/check_before_final_placement_output.txt'),
    (EV + 'process/commit_message.txt', 'fsp_final/commit_message.txt'),
    (EV + 'process/orchestrator_clock.txt', 'fsp_final/orchestrator_clock_snapshot.txt'),
    (EV + 'process/orchestrator_transcript_audits.txt', 'fsp_final/orchestrator_transcript_audits.txt'),
    (EV + 'process/messages_to_subagent.txt', 'fsp_final/messages_to_subagent.txt'),
    (EV + 'process/briefs/brief_phase1.md', 'fsp_inputs_open/brief_fsp.md'),
    (EV + 'process/briefs/brief_phase2.md', 'fsp_inputs_phase2/brief_fsp_phase2.md'),
    (EV + 'process/briefs/my_failures_to_phase2.txt', 'fsp_inputs_phase2/my_failures.txt'),
    (EV + 'process/briefs/brief_phase3.md', 'fsp_inputs_phase3/brief_fsp_phase3.md'),
    (EV + 'process/briefs/my_failures_to_phase3.txt', 'fsp_inputs_phase3/my_failures.txt'),
    (EV + 'process/baseline_script.sh.txt', 'review_fsp/baseline.sh'),
    (EV + 'process/baseline_out.txt', 'review_fsp/baseline_out.txt'),
    (EV + 'process/check_script.sh.txt', 'review_fsp/check.sh'),
    (EV + 'process/audit_phase.py', 'review_fsp/audit_phase.py'),
    (EV + 'process/paths_touched.py', 'review_fsp/paths_touched.py'),
    (EV + 'process/list_script_runs.py', 'review_fsp/list_script_runs.py'),
    (EV + 'process/make_audits_file.sh.txt', 'review_fsp/make_audits_file.sh'),
    (EV + 'process/my_errors.py', 'review_fsp/my_errors.py'),
    (EV + 'process/my_calls.py', 'review_fsp/my_calls.py'),
    (EV + 'process/extract_sent.py', 'review_fsp/extract_sent.py'),
    (EV + 'process/find_issue_message.py', 'review_fsp/find_issue_message.py'),
    (EV + 'process/issue_message.json', 'review_fsp/issue_message.json'),
    (EV + 'process/compose_verbatim.py', 'review_fsp/compose_verbatim.py'),
    (EV + 'process/verbatim_header_template.md', 'review_fsp/verbatim_header_template.md'),
    (EV + 'process/stage_fsp.py', 'review_fsp/stage_fsp.py'),
]
# optional entries, present once the corresponding scratch file exists
OPTIONAL = [
    (EV + 'process/briefs/brief_phase4.md', 'fsp_inputs_phase4/brief_fsp_phase4.md'),
    (EV + 'process/briefs/my_failures_to_phase4.txt', 'fsp_inputs_phase4/my_failures.txt'),
    (EV + 'process/briefs/brief_phase5.md', 'fsp_inputs_phase5/brief_fsp_phase5.md'),
    (EV + 'process/briefs/my_failures_to_phase5.txt', 'fsp_inputs_phase5/my_failures.txt'),
    (EV + 'process/session_review_of_report_draft.txt', 'fsp_inputs_phase4/session_review_of_main_text.txt'),
    (EV + 'process/session_decisions_on_first_reading.txt', 'fsp_inputs_phase4/session_decisions_on_pass1.txt'),
    (EV + 'process/session_decisions_on_second_reading.txt', 'fsp_inputs_phase5/session_decisions_on_pass2.txt'),
    (EV + 'process/report_versions/report_draft_v1.md', 'fsp_final/report_versions/main_text_v1.md'),
    (EV + 'process/report_versions/changes_draft_to_report.txt', 'fsp_final/report_versions/changes_main_v1_to_v2.txt'),
    (EV + 'process/report_versions/citation_check_of_report.txt', 'fsp_final/report_versions/cite_check_final_out.txt'),
    (EV + 'process/cite_check_fsp.py', 'review_fsp/cite_check_fsp.py'),
    (EV + 'process/edit_once.py', 'review_fsp/edit_once.py'),
    (EV + 'process/rewrap.py', 'review_fsp/rewrap.py'),
    (EV + 'process/first_versions/evidence_README.md', 'fsp_final/v1/evidence_README.md'),
    (EV + 'process/first_versions/nanoda_README.md', 'fsp_final/v1/nanoda_README.md'),
    (EV + 'process/first_versions/commit_message.txt', 'fsp_final/v1/commit_message.txt'),
    (EV + 'process/second_versions/evidence_README.md', 'fsp_final/v2/evidence_README.md'),
    (EV + 'process/second_versions/nanoda_README.md', 'fsp_final/v2/nanoda_README.md'),
    (EV + 'process/second_versions/commit_message.txt', 'fsp_final/v2/commit_message.txt'),
    (EV + 'process/changes_first_to_second.txt', 'fsp_final/v2/changes_v1_to_v2.txt'),
    (EV + 'process/changes_second_to_third.txt', 'fsp_final/v3/changes_v2_to_v3.txt'),
    (EV + 'process/edits_second_to_third/edits_readme_2.txt', 'review_fsp/edits_readme_2.txt'),
    (EV + 'process/edits_second_to_third/edits_nanoda_readme_2.txt', 'review_fsp/edits_nanoda_readme_2.txt'),
    (EV + 'process/edits_second_to_third/edits_msg_3.txt', 'review_fsp/edits_msg_3.txt'),
]
M += [(d, s) for d, s in OPTIONAL if os.path.exists(SP + '/' + s)]
# the nanoda check's staged evidence, every file but its README (which is one of the texts under review)
NAN = SP + '/fsp_orch_evidence/nanoda'
for dp, dn, fn in sorted(os.walk(NAN)):
    for f in sorted(fn):
        rel = os.path.relpath(os.path.join(dp, f), NAN)
        if rel != 'README.md':
            M.append((EV + 'nanoda/' + rel, 'fsp_orch_evidence/nanoda/' + rel))
OK = re.compile(r'^(docs/m2_plateau_first_single_pass_report\.md|docs/m2_plateau_first_single_pass_evidence/[A-Za-z0-9_./-]+)$')
BAD_EXT = ('.lean', '.olean', '.ilean', '.ndjson')
dsts = [d for d, _ in M]
assert len(set(dsts)) == len(dsts)
for d in dsts:
    assert OK.match(d) and not d.endswith(BAD_EXT) and '..' not in d, d
if list_only:
    print('# The files the session places from its staging tree (repository-relative path  <-  source in the scratchpad SP):')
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
    with open(p, 'xb') as f: f.write(data)
    os.chmod(p, 0o644)
    rows.append((hashlib.sha256(data).hexdigest(), len(data), d, s))
for dp, dn, fn in os.walk(os.path.join(out, 'place')):
    os.chmod(dp, 0o755)
text = ''.join('%s  %d  %s  <-  SP/%s\n' % r for r in rows)
open(os.path.join(out, 'MANIFEST.txt'), 'x', encoding='utf-8').write(text)
print('staged: %d files, %d bytes (%d of them empty); manifest sha256 %s' % (
    len(rows), sum(r[1] for r in rows), sum(1 for r in rows if r[1] == 0), hashlib.sha256(text.encode()).hexdigest()))
