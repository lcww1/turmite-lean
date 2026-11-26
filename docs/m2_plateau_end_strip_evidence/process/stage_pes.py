#!/usr/bin/env python3
"""Orchestrator (plateau end strip): build the staging tree of the session's files to be placed (at
repository-relative paths under <dir>/place) and its manifest <dir>/MANIFEST.txt (sha256, size, repository-relative
path, source). Reads the session's scratch only; writes only <dir>.
Usage: python3 -I stage_pes.py <new staging dir> [--list-only]     (the directory must not exist)"""
import hashlib, os, re, sys
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
out = sys.argv[1]
list_only = '--list-only' in sys.argv
EV = 'docs/m2_plateau_end_strip_evidence/'
M = [
    ('docs/m2_plateau_end_strip_report.md', 'pes_final/m2_plateau_end_strip_report.md'),
    (EV + 'README.md', 'pes_final/evidence_README.md'),
    (EV + 'codex_review_RESULT.json', 'pes_inputs_open/codex_review_RESULT.json'),
    (EV + 'correction/orchestrator_edits_1.txt', 'review_pes/edits_append_1.txt'),
    (EV + 'correction/orchestrator_append_section_v3_pinned.md', 'review_pes/append_section_v3.md'),
    (EV + 'correction/orchestrator_edits_2.txt', 'review_pes/edits_append_2.txt'),
    (EV + 'orchestrator_checks/targets_fixed.lean.txt', 'review_pes/targets_fixed.lean'),
    (EV + 'orchestrator_checks/targets_fixed_out.txt', 'review_pes/targets_fixed_out.txt'),
    (EV + 'orchestrator_checks/orchestrator_note_before_brief.md', 'review_pes/sealed_note_pes.md'),
    (EV + 'orchestrator_checks/make_conform_orch.py', 'review_pes/make_conform_orch.py'),
    (EV + 'orchestrator_checks/conform_orch.lean.txt', 'review_pes/conform_orch.lean'),
    (EV + 'orchestrator_checks/conform_orch_out.txt', 'review_pes/conform_orch_out.txt'),
    (EV + 'orchestrator_checks/cite_check_pes.py', 'review_pes/cite_check_pes.py'),
    (EV + 'orchestrator_checks/cite_check_append_v2_out.txt', 'pes_final/cite_check_append_v2_out.txt'),
    (EV + 'orchestrator_checks/cite_check_append_v3_out.txt', 'pes_final/cite_check_append_v3_out.txt'),
    (EV + 'orchestrator_checks/cite_check_append_v4_out.txt', 'pes_final/cite_check_append_v4_out.txt'),
    (EV + 'orchestrator_checks/cite_check_report_out.txt', 'pes_final/cite_check_report_out.txt'),
    (EV + 'orchestrator_checks/ctx_search.py', 'review_pes/ctx_search.py'),
    (EV + 'orchestrator_checks/extra_checks_pes.py', 'review_pes/extra_checks_pes.py'),
    (EV + 'orchestrator_checks/olean_compare_pes.lean.txt', 'review_pes/olean_compare_pes.lean'),
    (EV + 'orchestrator_checks/adapt_nanoda_scripts.py', 'review_pes/adapt_nanoda_scripts.py'),
    (EV + 'orchestrator_checks/stage_nanoda.py', 'review_pes/stage_nanoda.py'),
    (EV + 'nanoda/README.md', 'pes_final/nanoda_README.md'),
    (EV + 'process/completion_record.md', 'pes_final/completion_record.md'),
    (EV + 'process/commit_message.txt', 'pes_final/commit_message.txt'),
    (EV + 'process/orchestrator_clock.txt', 'pes_final/orchestrator_clock_snapshot.txt'),
    (EV + 'process/briefs/brief_phases_1_and_2.md', 'pes_inputs_open/brief_pes.md'),
    (EV + 'process/briefs/go_ahead_phase2.md', 'pes_inputs_phase2/go_ahead_phase2.md'),
    (EV + 'process/briefs/go_ahead_phase2b.md', 'pes_inputs_phase2b/go_ahead_phase2b.md'),
    (EV + 'process/briefs/brief_phase3.md', 'pes_inputs_phase3/brief_pes_phase3.md'),
    (EV + 'process/briefs/my_failures_to_phase3.txt', 'pes_inputs_phase3/my_failures.txt'),
    (EV + 'process/briefs/brief_phase4.md', 'pes_inputs_phase4/brief_pes_phase4.md'),
    (EV + 'process/baseline_script.sh.txt', 'review_pes/baseline.sh'),
    (EV + 'process/check_script.sh.txt', 'review_pes/check.sh'),
    (EV + 'process/check_before_final_placement_output.txt', 'pes_final/check_before_final_placement_output.txt'),
    (EV + 'process/orchestrator_transcript_audits.txt', 'pes_final/orchestrator_transcript_audits.txt'),
    (EV + 'process/audit_phase.py', 'review_pes/audit_phase.py'),
    (EV + 'process/paths_touched.py', 'review_pes/paths_touched.py'),
    (EV + 'process/list_script_runs.py', 'review_pes/list_script_runs.py'),
    (EV + 'process/full_commands.py', 'review_pes/full_commands.py'),
    (EV + 'process/failscan.py', 'review_pr/failscan.py'),
    (EV + 'process/make_audits_file.py', 'review_pes/make_audits_file.py'),
    (EV + 'process/extract_commission.py', 'review_pr/extract_commission.py'),
    (EV + 'process/compose_verbatim.py', 'review_pr/compose_verbatim.py'),
    (EV + 'process/verbatim_header_template.md', 'review_pes/verbatim_header_template.md'),
    (EV + 'process/stage_pes.py', 'review_pes/stage_pes.py'),
]
# optional entries, present once the corresponding scratch file exists
OPTIONAL = [
    (EV + 'process/briefs/brief_phase4b.md', 'pes_inputs_phase4b/brief_pes_phase4b.md'),
    (EV + 'process/briefs/brief_phase4c.md', 'pes_inputs_phase4c/brief_pes_phase4c.md'),
    (EV + 'process/first_versions/m2_plateau_end_strip_report.md', 'pes_final/v1/m2_plateau_end_strip_report.md'),
    (EV + 'process/first_versions/completion_record.md', 'pes_final/v1/completion_record.md'),
    (EV + 'process/first_versions/evidence_README.md', 'pes_final/v1/evidence_README.md'),
    (EV + 'process/first_versions/commit_message.txt', 'pes_final/v1/commit_message.txt'),
    (EV + 'process/first_versions/nanoda_README.md', 'pes_final/v1/nanoda_README.md'),
    (EV + 'process/changes_first_to_second.txt', 'pes_final/v2/changes_v1_to_v2.txt'),
    (EV + 'process/changes_second_to_third.txt', 'pes_final/v3/changes_v2_to_v3.txt'),
]
M += [(d, s) for d, s in OPTIONAL if os.path.exists(SP + '/' + s)]
# the nanoda audit's staged evidence, every file but its README (which is one of the texts under review)
NAN = SP + '/pes_orch_evidence/nanoda'
for dp, dn, fn in sorted(os.walk(NAN)):
    for f in sorted(fn):
        rel = os.path.relpath(os.path.join(dp, f), NAN)
        if rel != 'README.md':
            M.append((EV + 'nanoda/' + rel, 'pes_orch_evidence/nanoda/' + rel))
LAST = [  # added by the subagent after the placement; the inventory last
    EV + 'process/review_of_session_texts_pass1.txt',
    EV + 'process/review_of_session_texts_pass1_v2.txt',
    EV + 'process/review_of_session_texts_pass1_v3.txt',
    EV + 'process/review_of_session_texts_pass2.txt',
    EV + 'process/failures_and_reruns_addendum.txt',
    EV + 'process/make_failures_and_reruns_addendum.py',
    EV + 'process/subagent_clock.txt',
    EV + 'process/subagent_conduct.txt',
    EV + 'process/subagent_failures.txt',
    EV + 'evidence_inventory.txt',
]
OK = re.compile(r'^(docs/m2_plateau_end_strip_report\.md|docs/m2_plateau_end_strip_evidence/[A-Za-z0-9_./-]+)$')
BAD_EXT = ('.lean', '.olean', '.ilean', '.ndjson')
dsts = [d for d, _ in M]
assert len(set(dsts)) == len(dsts) and not set(dsts) & set(LAST)
for d in dsts + LAST:
    assert OK.match(d) and not d.endswith(BAD_EXT) and '..' not in d, d
if list_only:
    print('# The session\'s files, to be placed from its staging tree (repository-relative path  <-  source in the scratchpad SP):')
    for d, s in M:
        print('%s  <-  SP/%s%s' % (d, s, '' if os.path.exists(SP + '/' + s) else '   (not written yet)'))
    print('# To be added by the subagent after that placement; the inventory last:')
    for d in LAST: print(d)
    print('# total: %d staged by the session + %d added by the subagent afterwards' % (len(M), len(LAST)))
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
