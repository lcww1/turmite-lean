#!/usr/bin/env python3
"""Orchestrator (nested archive symlinks; corrections to the K and anchor E paper): build the staging tree of the files that the
session hands over for placement (at repository-relative paths under <dir>/place) and its manifest
<dir>/MANIFEST.txt (sha256, size, repository-relative path, source). Reads the scratchpad only; writes only <dir>.
Usage: python3 -I stage_nsc.py <new staging dir> <final texts dir> <stage inputs dir>   (the staging dir must not exist)
       python3 -I stage_nsc.py --list-only <final texts dir> <stage inputs dir>         (prints the map and marks sources not written yet)
<final texts dir> and <stage inputs dir> are given relative to the scratchpad (for example nsc_final/final_1 and
nsc_final/stage_inputs_1). Shell scripts are placed with the added suffix .txt."""
import hashlib, os, re, sys
SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
list_only = sys.argv[1] == '--list-only'
out = None if list_only else sys.argv[1]
FI, SI = sys.argv[2].rstrip('/') + '/', sys.argv[3].rstrip('/') + '/'
EV = 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence/'
SS, PA, PS = EV + 'guard/session_sample/', EV + 'paper/', EV + 'process/session/'
RK, RG, RP = 'review_nsc/', 'review_gka/', 'review_psf/'
M = [
    (EV + 'README.md', FI + 'evidence_README.md'),
    # the session's own sample of the guard
    (SS + 'my_guard_sample_v3.py', RK + 'my_guard_sample_v3.py'),
    (SS + 'sample_base_dryrun_console.txt', RK + 'sample_base_dryrun_console.txt'),
    (SS + 'sample_base_dryrun_results_scratch_volume.json', RK + 'sample_base_dryrun/results_scratch_volume.json'),
    (SS + 'sample_v4_r1_console.txt', RK + 'sample_v4_r1_console.txt'),
    (SS + 'sample_v4_r1_results_scratch_volume.json', RK + 'sample_v4_r1/results_scratch_volume.json'),
    (SS + 'sample_v4_r1_results_case_sensitive_image.json', RK + 'sample_v4_r1/results_case_sensitive_image.json'),
    (SS + 'my_diff_base_v4.txt', RK + 'my_diff_base_v4.txt'),
    # the production run: the session's own byte comparison of the five outputs
    (EV + 'focused_run/session_cmp_of_five_outputs.txt', RK + 'session_cmp_of_five_outputs.txt'),
    (EV + 'focused_run/session_cmp_of_five_outputs_first_wrong_signature_count.txt', RK + 'session_cmp_of_five_outputs_first_wrong_signature_count.txt'),
    # the paper part: the session's closed source notes and its citation checks
    (PA + 'session_note_closed.md', RK + 'paper_note_closed.md'),
    (PA + 'cite_check_nsc.py', RK + 'cite_check_nsc.py'),
    (PA + 'cite_check_nsc_v2.py', RK + 'cite_check_nsc_v2.py'),
    (PA + 'session_cite_check_of_final_text.txt', SI + 'cite_check_main_text_final.txt'),
    # the preservation baseline and the state checks
    (PS + 'baseline_out.txt', RK + 'baseline_out.txt'),
    (PS + 'tracked.sha256', 'baseline_nsc/tracked.sha256'),
    (PS + 'archives_tracked.sha256', 'baseline_nsc/archives_tracked.sha256'),
    (PS + 'untracked_list_digest.txt', SI + 'untracked_list_digest.txt'),
    (PS + 'check_at_launch_output.txt', RK + 'check_pre_at_launch.txt'),
    (PS + 'check_after_phase1_output.txt', RK + 'check_pre_after_phase1.txt'),
    (PS + 'check_after_phase2_output.txt', RK + 'check_pre_after_phase2.txt'),
    (PS + 'check_before_final_placement_output.txt', SI + 'check_before_final_placement_output.txt'),
    # no stage evaluation; the session's own commands
    (PS + 'no_eval_check_nsc.sh.txt', RK + 'no_eval_check_nsc.sh'),
    (PS + 'no_eval_check_output.txt', SI + 'no_eval_check_output.txt'),
    (PS + 'session_commands_check_nsc.py', RK + 'session_commands_check_nsc.py'),
    (PS + 'session_commands_check_output.txt', SI + 'session_commands_check_output.txt'),
    (PS + 'subagent_tool_starts_nsc.py', RK + 'subagent_tool_starts_nsc.py'),
    (PS + 'subagent_tool_starts_output.txt', SI + 'subagent_tool_starts_output.txt'),
    (PS + 'sim_words_check_nsc.py', RK + 'sim_words_check_nsc.py'),
    (PS + 'sim_words_check_output.txt', SI + 'sim_words_check_output.txt'),
    # the comparison of the placed tree with the parent runs after the placement: only its script is here
    (PS + 'compare_placed_nsc.py', RK + 'compare_placed_nsc.py'),
    # how the work went: the session's files
    (PS + 'extract_commission_rerun_output.txt', SI + 'extract_commission_rerun_output.txt'),
    (PS + 'compose_verbatim.py', RG + 'compose_verbatim.py'),
    (PS + 'header_template_nsc.md', RK + 'header_template_nsc.md'),
    (PS + 'record_first_composition_superseded.md', RK + 'record_first_composition_superseded.md'),
    (PS + 'messages_to_subagent.txt', SI + 'messages_to_subagent.txt'),
    (PS + 'extract_sent.py', RP + 'extract_sent.py'),
    (PS + 'find_send_stamp.py', RP + 'find_send_stamp.py'),
    (PS + 'orchestrator_clock.txt', SI + 'orchestrator_clock_snapshot.txt'),
    (PS + 'orchestrator_transcript_audits.txt', SI + 'orchestrator_transcript_audits.txt'),
    (PS + 'submitted_inputs_dump.py', RG + 'p1_bash_dump.py'),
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
    (PS + 'stage_nsc.py', RK + 'stage_nsc.py'),
    (PS + 'make_stage_inputs_nsc.sh.txt', RK + 'make_stage_inputs_nsc.sh'),
    (PS + 'place_nsc.py', RK + 'place_nsc.py'),
    (PS + 'names_check_tree.py', RK + 'names_check_tree.py'),
    (PS + 'names_check_of_staged_trees_output.txt', SI + 'names_check_of_staged_trees_output.txt'),
    (PS + 'verify_tree_nsc.py', RK + 'verify_tree_nsc.py'),
    (PS + 'verify_commit_nsc.py', RK + 'verify_commit_nsc.py'),
    (PS + 'my_failures.txt', SI + 'my_failures.txt'),
    (PS + 'session_decisions_on_readings.txt', SI + 'session_decisions_on_readings.txt'),
    (PS + 'briefs/brief_phase1.md', 'nsc_inputs_open/brief_nsc.md'),
    (PS + 'briefs/brief_phase2.md', 'nsc_inputs_phase2/brief_nsc_phase2.md'),
    (PS + 'briefs/brief_paper.md', 'nsc_inputs_paper/brief_nsc_paper.md'),
    (PS + 'briefs/lean_files_no_replay.txt', 'nsc_inputs_paper/lean_files_no_replay.txt'),
    # two earlier versions of the commit brief, neither of them sent
    (PS + 'briefs/commit_superseded/brief_nsc_commit_first_version_wrong_quotation.md', RK + 'brief_nsc_commit_first_version_wrong_quotation.md'),
    (PS + 'briefs/commit_superseded/brief_nsc_commit_second_version_before_the_order_changed.md', RK + 'brief_nsc_commit_second_version_before_the_order_changed.md'),
]
# the per-phase submitted-input dumps and state checks that exist at staging time
import glob
for f in (sorted(glob.glob(SP + '/review_nsc/*_submitted_inputs.txt')) + sorted(glob.glob(SP + '/review_nsc/check_pre_after_p[0-9]*.txt'))
          + sorted(glob.glob(SP + '/review_nsc/check_pre_before_p[0-9]*.txt')) + sorted(glob.glob(SP + '/review_nsc/cite_check_*_v[0-9]*.txt'))):
    M.append((PS + 'checks/' + os.path.basename(f), 'review_nsc/' + os.path.basename(f)))
# later briefs, readings and text versions exist only once they are written: every file of these folders is taken
for folder, dest in (('nsc_inputs_p2', PS + 'briefs/p2/'), ('nsc_inputs_p3', PS + 'briefs/p3/'), ('nsc_inputs_p4', PS + 'briefs/p4/'), ('nsc_inputs_p5', PS + 'briefs/p5/'),
                     ('nsc_inputs_commit', PS + 'briefs/commit/'), (SI + 'session_text_versions', PS + 'session_text_versions/')):
    base = os.path.join(SP, folder)
    if os.path.isdir(base):
        for dp, dn, fn in sorted(os.walk(base)):
            for f in sorted(fn):
                rel = os.path.relpath(os.path.join(dp, f), base)
                M.append((dest + rel + ('.txt' if rel.endswith('.sh') else ''), folder + '/' + rel))
OK = re.compile(r'^docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence/[A-Za-z0-9_./-]+$')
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
