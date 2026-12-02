#!/usr/bin/env python3
"""Orchestrator (focused archive guard; component K and anchor E): build the staging tree of the files that the
session hands over for placement (at repository-relative paths under <dir>/place) and its manifest
<dir>/MANIFEST.txt (sha256, size, repository-relative path, source). Reads the scratchpad only; writes only <dir>.
Usage: python3 -I stage_gka.py <new staging dir> <final texts dir> <stage inputs dir>   (the staging dir must not exist)
       python3 -I stage_gka.py --list-only <final texts dir> <stage inputs dir>         (prints the map and marks sources not written yet)
<final texts dir> and <stage inputs dir> are given relative to the scratchpad (for example gka_final/final_1 and
gka_final/stage_inputs_1). Shell scripts are placed with the added suffix .txt."""
import hashlib, os, re, sys
SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
list_only = sys.argv[1] == '--list-only'
out = None if list_only else sys.argv[1]
FI, SI = sys.argv[2].rstrip('/') + '/', sys.argv[3].rstrip('/') + '/'
EV = 'docs/m2_focused_archive_guard_component_k_anchor_e_evidence/'
SS, PA, PS = EV + 'guard/session_sample/', EV + 'paper/', EV + 'process/session/'
RK, RP = 'review_gka/', 'review_psf/'
M = [
    (EV + 'README.md', FI + 'evidence_README.md'),
    # the session's own sample of the guard
    (SS + 'my_guard_sample.py', RK + 'my_guard_sample.py'),
    (SS + 'my_guard_sample_v1_as_run.py', RK + 'my_guard_sample_v1_as_run.py'),
    (SS + 'sample_base_dryrun2_results_scratch_volume.json', RK + 'sample_base_dryrun2/results_scratch_volume.json'),
    (SS + 'sample_v1_r1_VOID_console.txt', RK + 'sample_v1_r1_console.txt'),
    (SS + 'sample_v1_r2_console.txt', RK + 'sample_v1_r2_console.txt'),
    (SS + 'sample_v1_r2_results_scratch_volume.json', RK + 'sample_v1_r2/results_scratch_volume.json'),
    (SS + 'sample_v1_r2_results_case_sensitive_image.json', RK + 'sample_v1_r2/results_case_sensitive_image.json'),
    (SS + 'sample_v1_r3_v2cases_results_scratch_volume.json', RK + 'sample_v1_r3_v2cases/results_scratch_volume.json'),
    (SS + 'sample_v2_r1_console.txt', RK + 'sample_v2_r1_console.txt'),
    (SS + 'sample_v2_r1_results_scratch_volume.json', RK + 'sample_v2_r1/results_scratch_volume.json'),
    (SS + 'sample_v2_r1_results_case_sensitive_image.json', RK + 'sample_v2_r1/results_case_sensitive_image.json'),
    # the paper part: the session's closed note and its citation check of the subagent's blind pass
    (PA + 'session_note_closed.md', RK + 'paper_note_closed.md'),
    (PA + 'session_cite_check_of_blind_pass.txt', RK + 'cite_check_blind_pass.txt'),
    (PA + 'cite_check_gka.py', RK + 'cite_check_gka.py'),
    (PA + 'session_cite_check_of_review.txt', RK + 'cite_check_review.txt'),
    (PA + 'session_cite_check_of_main_text_v1.txt', RK + 'cite_check_main_text_v1.txt'),
    (PA + 'session_cite_check_of_main_text_final.txt', SI + 'cite_check_main_text_final.txt'),
    # the production run: the session's own byte comparison of the five outputs
    (EV + 'focused_run/session_cmp_of_five_outputs.txt', 'gka_inputs_p3/session_cmp_of_five_outputs.txt'),
    (PS + 'check_after_p2_output.txt', RK + 'check_pre_after_P2.txt'),
    (PS + 'check_after_p3_output.txt', RK + 'check_pre_after_P3.txt'),
    (PS + 'check_after_p4_output.txt', RK + 'check_pre_after_P4.txt'),
    (PS + 'phase1_submitted_inputs.txt', RK + 'phase1_submitted_inputs.txt'),
    (PS + 'phase2_submitted_inputs.txt', RK + 'phase2_submitted_inputs.txt'),
    (PS + 'p2_submitted_inputs.txt', RK + 'p2_submitted_inputs.txt'),
    (PS + 'p3_submitted_inputs.txt', RK + 'p3_submitted_inputs.txt'),
    (PS + 'p4_submitted_inputs.txt', RK + 'p4_submitted_inputs.txt'),
    (PS + 'p5_submitted_inputs.txt', RK + 'p5_submitted_inputs.txt'),
    (PS + 'check_after_p5_output.txt', RK + 'check_pre_after_P5.txt'),
    (PS + 'audits_phase1_corrected_window.txt', RK + 'audits_phase1_corrected_window.txt'),
    (PS + 'audits_phaseP5_WRONG_window_from_032800.txt', RK + 'audits_phaseP5_WRONG_window_from_032800.txt'),
    (PS + 'p5_submitted_inputs_WRONG_window.txt', RK + 'p5_submitted_inputs_WRONG_window.txt'),
    (PS + 'audits_phase1_WRONG_cumulative_rerun.txt', RK + 'audits_phase1_WRONG_cumulative_rerun.txt'),
    (PA + 'session_cite_check_of_main_text_v3.txt', RK + 'cite_check_main_text_v3.txt'),
    (PA + 'session_cite_check_of_main_text_v2.txt', RK + 'cite_check_main_text_v2.txt'),
    (PS + 'names_check_tree.py', RK + 'names_check_tree.py'),
    (PS + 'names_check_of_staged_trees_output.txt', SI + 'names_check_of_staged_trees_output.txt'),
    (PS + 'place_gka.py', RK + 'place_gka.py'),
    # the preservation baseline and the state checks
    (PS + 'baseline_out.txt', RK + 'baseline_out.txt'),
    (PS + 'tracked.sha256', 'baseline_gka/tracked.sha256'),
    (PS + 'archives_tracked.sha256', 'baseline_gka/archives_tracked.sha256'),
    (PS + 'untracked_list_digest.txt', SI + 'untracked_list_digest.txt'),
    (PS + 'check_before_final_placement_output.txt', SI + 'check_before_final_placement_output.txt'),
    # no stage evaluation; the session's own commands
    (PS + 'no_eval_check_gka.sh.txt', RK + 'no_eval_check_gka.sh'),
    (PS + 'no_eval_check_output.txt', SI + 'no_eval_check_output.txt'),
    (PS + 'session_commands_check_gka.py', RK + 'session_commands_check_gka.py'),
    (PS + 'session_commands_check_output.txt', SI + 'session_commands_check_output.txt'),
    # how the work went: the session's files
    (PS + 'extract_commission_rerun_output.txt', SI + 'extract_commission_rerun_output.txt'),
    (PS + 'compose_verbatim.py', RK + 'compose_verbatim.py'),
    (PS + 'header_template_gka.md', RK + 'header_template_gka.md'),
    (PS + 'messages_to_subagent.txt', SI + 'messages_to_subagent.txt'),
    (PS + 'extract_sent.py', RP + 'extract_sent.py'),
    (PS + 'find_send_stamp.py', RP + 'find_send_stamp.py'),
    (PS + 'orchestrator_clock.txt', SI + 'orchestrator_clock_snapshot.txt'),
    (PS + 'orchestrator_transcript_audits.txt', SI + 'orchestrator_transcript_audits.txt'),
    (PS + 'p1_submitted_inputs.txt', RK + 'p1_submitted_inputs.txt'),
    (PS + 'p1_bash_dump.py', RK + 'p1_bash_dump.py'),
    (PS + 'audit_phase.py', RP + 'audit_phase.py'),
    (PS + 'paths_touched.py', RP + 'paths_touched.py'),
    (PS + 'relative_paths.py', RP + 'relative_paths.py'),
    (PS + 'multi_call_messages.py', RP + 'multi_call_messages.py'),
    (PS + 'bash_timeline.py', RP + 'bash_timeline.py'),
    (PS + 'make_audits_file.sh.txt', RP + 'make_audits_file.sh'),
    (PS + 'make_audits_all.sh.txt', RP + 'make_audits_all.sh'),
    (PS + 'baseline_script.sh.txt', RK + 'baseline.sh'),
    (PS + 'check_script.sh.txt', RK + 'check.sh'),
    (PS + 'clock_script.sh.txt', RK + 'clock.sh'),
    (PS + 'stage_gka.py', RK + 'stage_gka.py'),
    (PS + 'make_stage_inputs_gka.sh.txt', RK + 'make_stage_inputs_gka.sh'),
    (PS + 'verify_tree_gka.py', RK + 'verify_tree_gka.py'),
    (PS + 'verify_commit_gka.py', RK + 'verify_commit_gka.py'),
    (PS + 'my_failures.txt', SI + 'my_failures.txt'),
    (PS + 'session_decisions_on_readings.txt', SI + 'session_decisions_on_readings.txt'),
    (PS + 'commit_message.txt', FI + 'commit_message.txt'),
    (PS + 'briefs/brief_phase1.md', 'gka_inputs_open/brief_gka.md'),
    (PS + 'briefs/brief_phase1b.md', 'gka_inputs_phase1b/brief_gka_phase1b.md'),
    (PS + 'briefs/brief_phase2.md', 'gka_inputs_phase2/brief_gka_phase2.md'),
    (PS + 'briefs/brief_paper_blind.md', 'gka_inputs_paper/brief_gka_paper_blind.md'),
    (PS + 'briefs/lean_files_no_replay.txt', 'gka_inputs_paper/lean_files_no_replay.txt'),
    (PS + 'briefs/brief_p2.md', 'gka_inputs_p2/brief_gka_p2.md'),
]
# later briefs, readings and text versions exist only once they are written: every file of these folders is taken
for folder, dest in (('gka_inputs_p3', PS + 'briefs/p3/'), ('gka_inputs_p4', PS + 'briefs/p4/'), ('gka_inputs_p5', PS + 'briefs/p5/'),
                     ('gka_inputs_commit', PS + 'briefs/commit/'), ('gka_final/earlier_versions', PS + 'session_text_versions/')):
    base = os.path.join(SP, folder)
    if os.path.isdir(base):
        for dp, dn, fn in sorted(os.walk(base)):
            for f in sorted(fn):
                rel = os.path.relpath(os.path.join(dp, f), base)
                M.append((dest + rel + ('.txt' if rel.endswith('.sh') else ''), folder + '/' + rel))
OK = re.compile(r'^docs/m2_focused_archive_guard_component_k_anchor_e_evidence/[A-Za-z0-9_./-]+$')
BAD_EXT = ('.lean', '.olean', '.ilean', '.ndjson', '.sh', '.dmg')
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
