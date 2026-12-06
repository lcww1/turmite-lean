#!/usr/bin/env python3
"""Orchestrator (lower-row separation and the equality case): build the staging tree of the milestone's files that
are not yet in the repository, in scratch, and the evidence manifest.

usage: python3 -I stage_lrs.py list
       python3 -I stage_lrs.py listall      (every destination of the session's map with its source's file name)
       python3 -I stage_lrs.py write <N> <report source file> <the subagent's stage folder name: stage_<k>>

`list` prints the session's own map (destination, source), the missing sources and the naming faults, and writes
nothing. `write` creates SP/lrs_stage_<N>/place/ (which must not exist) and copies into it, at repository-relative
paths: (1) the session's files of the map below; (2) the session's staged nanoda evidence (SP/lrs_orch_evidence/nanoda);
(3) the subagent's staging tree (SP/lrs/stage_<k>/place), file by file, each file checked against the subagent's own
MANIFEST.txt (sha256 and size); (3b) the subagent's staging records (its left-out list, its notes if any, manifest
and map) under process/subagent_staging/; (4) the report. It refuses a destination that exists in the repository or
is claimed twice, a name outside [A-Za-z0-9_.-], a forbidden suffix (.lean, .olean, .ilean, .ndjson) under docs/, and
a link. Then it writes the evidence manifest MANIFEST.sha256 (one line per file: sha256, two spaces, size in bytes,
two spaces, repository-relative path) for EVERY file of the milestone except the manifest itself: the staged files
and the files already placed in the repository (the verbatim record, the module, the five driver files, the fourteen
outputs of the accepted verifier's run). Copies are byte copies with mode 644. No file content is displayed."""
import hashlib, os, pathlib, re, shutil, sys

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
REPO = pathlib.Path('/Users/liamwelsh/Claude/turmite-lean')
R = SP / 'review_lrs'
X = SP / 'lrs_orch_stage_inputs'
EV = 'docs/m2_lower_row_separation_equality_case_evidence/'
REPORT = 'docs/m2_lower_row_separation_equality_case_report.md'
PLACED = ['docs/m2_lower_row_separation_equality_case_instruction_verbatim.md',
          'TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean',
          'scripts/plateau_lower_row_separation/KernelAudit.lean', 'scripts/plateau_lower_row_separation/TheoremStatements.lean',
          'scripts/plateau_lower_row_separation/check_outputs.py', 'scripts/plateau_lower_row_separation/expected_theorem_statements.txt',
          'scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh']
BAD = ('.lean', '.olean', '.ilean', '.ndjson')

OC, PR = EV + 'orchestrator_checks/', EV + 'process/'
M = []


def add(dst, src):
    M.append((dst, pathlib.Path(src)))


# (a) the session's checks: scripts as they ran and their outputs (R = the review folder; X = files made for staging)
for name, src in (
        ('targets_fixed.lean.txt', SP / 'lrs_inputs_open/targets_fixed.lean'),
        ('targets_fixed_out.txt', SP / 'lrs_inputs_open/targets_fixed_out.txt'),
        ('make_conform_orch_lrs.py', R / 'make_conform_orch_lrs.py'), ('conform_orch.lean.txt', R / 'conform_orch.lean'),
        ('conform_orch_out.txt', R / 'conform_orch_out.txt'), ('pp_compare_lrs.py', R / 'pp_compare_lrs.py'),
        ('pp_compare_output.txt', R / 'pp_compare_output.txt'),
        ('signatures_vs_targets_lrs.py', R / 'signatures_vs_targets_lrs.py'),
        ('signatures_vs_targets_output_development.txt', R / 'signatures_vs_targets_output_development.txt'),
        ('signatures_vs_targets_output_record.txt', R / 'signatures_vs_targets_output_record.txt'),
        ('driver_vs_model_lrs.py', R / 'driver_vs_model_lrs.py'), ('driver_vs_model_output.txt', R / 'driver_vs_model_output.txt'),
        ('make_my_sample_lrs.py', R / 'make_my_sample_lrs.py'), ('my_checker_sample_lrs.py', R / 'my_checker_sample_lrs.py'),
        ('my_checker_sample_output_1.txt', R / 'my_checker_sample_output_1.txt'),
        ('my_checker_sample_times_1.txt', R / 'my_checker_sample_times_1.txt'),
        ('my_checker_run_on_record_output.txt', R / 'my_checker_run_on_record_output.txt'),
        ('outputs_identity_check_lrs.py', R / 'outputs_identity_check_lrs.py'),
        ('outputs_identity_check_output.txt', R / 'outputs_identity_check_output.txt'),
        ('record_run_writes_check_lrs.sh.txt', R / 'record_run_writes_check_lrs.sh'),
        ('record_run_writes_check_output_run1.txt', R / 'record_run_writes_check_output_run1.txt'),
        ('record_run_writes_check_output_runs2to4.txt', R / 'record_run_writes_check_output_runs2to4.txt'),
        ('no_eval_check_lrs.sh.txt', R / 'no_eval_check_lrs.sh'),
        ('no_eval_check_output.txt', R / 'no_eval_check_output_after_P3.txt'),
        ('no_eval_check_before_placement_output.txt', X / 'no_eval_check_before_placement_output.txt'),
        ('lean_files_no_replay.txt', SP / 'lrs_inputs_open/lean_files_no_replay.txt'), ('where_decl.py', R / 'where_decl.py'),
        ('roots_vs_phase1_inventory_lrs.py', R / 'roots_vs_phase1_inventory_lrs.py'),
        ('my_nanoda_folder_calls_lrs.py', R / 'my_nanoda_folder_calls_lrs.py'),
        ('my_nanoda_folder_calls_output.txt', X / 'my_nanoda_folder_calls_output.txt'),
        ('olean_bytes_compare_output.txt', R / 'olean_bytes_compare_output.txt'),
        ('relative_paths_by_phase_output.txt', X / 'relative_paths_by_phase_output.txt'),
        ('session_note_lrs.md', R / 'session_note_lrs_v1_frozen.md'),
        ('findings_on_paper_v1.md', R / 'findings_on_paper_v1.md'),
        ('check_subagent_stage_lrs.py', R / 'check_subagent_stage_lrs.py'),
        ('check_subagent_stage_final_output.txt', X / 'check_subagent_stage_final_output.txt'),
        ('privacy_counts_lrs.py', R / 'privacy_counts_lrs.py'),
        ('main_text_check_lrs.py', R / 'main_text_check_lrs.py'),
        ('main_text_check_output.txt', X / 'main_text_check_output.txt'),
        ('cite_check_lrs.py', R / 'cite_check_lrs.py'),
        ('cite_check_output.txt', X / 'cite_check_output.txt'),
        ('error_results_lrs.py', R / 'error_results_lrs.py'),
        ('error_results_phase4_output.txt', R / 'error_results_P4_output.txt'),
        ('subagent_compaction_marks_lrs.py', R / 'subagent_compaction_marks_lrs.py'),
        ('subagent_compaction_marks_output.txt', X / 'subagent_compaction_marks_output.txt'),
        ('untracked_list_digest.txt', X / 'untracked_list_digest.txt'),
        ('subagent_process_commands_lrs.py', R / 'subagent_process_commands_lrs.py'),
        ('subagent_process_commands_output.txt', X / 'subagent_process_commands_output.txt'),
        ('my_process_commands_lrs.py', R / 'my_process_commands_lrs.py'),
        ('my_process_commands_output.txt', X / 'my_process_commands_output.txt'),
        ('check_before_final_placement_output.txt', X / 'check_before_final_placement_output.txt')):
    add(OC + name, src)
for p in sorted(X.glob('check_after_phase*_output.txt')) + sorted(X.glob('check_subagent_stage_[0-9]*_output.txt')) \
        + sorted(X.glob('main_text_check_output_v*.txt')) + sorted(X.glob('extra_*')):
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
        ('extract_commission_lrs.py', R / 'extract_commission_lrs.py'), ('compose_verbatim.py', R / 'compose_verbatim.py'),
        ('header_template_lrs.md', R / 'header_template_lrs.md'), ('quote_check_brief.py', R / 'quote_check_brief.py'),
        # NOT staged: check.sh and baseline.sh (they hold the patterns that filter the author's untracked entries)
        ('adapt_tools_lrs.py', R / 'adapt_tools_lrs.py'), ('adapt_tools2_lrs.py', R / 'adapt_tools2_lrs.py'),
        ('adapt_tools3_lrs.py', R / 'adapt_tools3_lrs.py'), ('adapt_tools4_lrs.py', R / 'adapt_tools4_lrs.py'),
        ('adapt_verify_commit_lrs.py', R / 'adapt_verify_commit_lrs.py'),
        ('stage_lrs.py', R / 'stage_lrs.py'), ('stage_nanoda_lrs.py', R / 'stage_nanoda_lrs.py'),
        ('verify_commit_lrs.py', R / 'verify_commit_lrs.py'), ('compare_placed_lrs.py', R / 'compare_placed_lrs.py'),
        ('briefs/brief_phase1.md', SP / 'lrs_inputs_open/brief_lrs.md'),
        ('briefs/brief_phase1b.md', SP / 'lrs_inputs_p1b/brief_lrs_phase1b.md'),
        ('briefs/brief_phase2.md', SP / 'lrs_inputs_phase2/brief_lrs_phase2.md'),
        ('briefs/brief_phase3.md', SP / 'lrs_inputs_phase3/brief_lrs_phase3.md'),
        ('extract_handback_lrs.py', R / 'extract_handback_lrs.py'),
        ('briefs/brief_phase4b.md', SP / 'lrs_inputs_phase4b/brief_lrs_phase4b.md'),
        ('briefs/brief_phase4.md', SP / 'lrs_inputs_phase4/brief_lrs_phase4.md'),
        ('briefs/session_figures_phase4.txt', SP / 'lrs_inputs_phase4/session_figures.txt'),
        ('briefs/my_failures_to_phase4.txt', SP / 'lrs_inputs_phase4/my_failures.txt')):
    add(PR + name, src)
# the bodies of the subagent's hand-backs from its Phase 4 stop on (taken from the session's record by
# extract_handback_lrs.py): subagent_handback_P<x>.txt -> process/subagent_handback_phase<x>.txt
for p in sorted(R.glob('subagent_handback_P*.txt')):
    add(PR + p.name.replace('subagent_handback_P', 'subagent_handback_phase'), p)
for d in sorted(SP.glob('lrs_inputs_phase[5-9]*')) + sorted(SP.glob('lrs_inputs_commit')):
    for p in sorted(d.iterdir()):
        if p.is_file():
            add(PR + 'briefs/' + d.name.replace('lrs_inputs_', '') + '/' + p.name, p)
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
    bad = [(d, faults(d)) for d, s in M if faults(d)]
    print('session map: %d destinations | sources missing: %d | naming or existence faults: %d' % (len(M), len(missing), len(bad)))
    for d in missing:
        print('   MISSING SOURCE for', d[len(EV):])
    for d, f in bad:
        print('   FAULT', f, d)
    sys.exit(0)

if mode == 'listall':
    for d, s in sorted(M):
        print('%s\t%s' % (d[len(EV):], s.name if s.is_file() else 'not written yet'))
    sys.exit(0)

assert mode == 'write'
N, report_src, SUBSTAGE = sys.argv[2], pathlib.Path(sys.argv[3]), sys.argv[4]
assert re.match(r'^stage_[0-9]+$', SUBSTAGE)
root = SP / ('lrs_stage_%s' % N) / 'place'
assert not root.parent.exists(), 'staging root exists'
plan = list(M)
nan = SP / 'lrs_orch_evidence/nanoda'
for p in sorted(nan.rglob('*')):
    assert not p.is_symlink()
    if p.is_file():
        plan.append((EV + 'nanoda/' + p.relative_to(nan).as_posix(), p))
sub = SP / 'lrs' / SUBSTAGE / 'place'
subman = {}
for l in open(SP / 'lrs' / SUBSTAGE / 'MANIFEST.txt', encoding='utf-8'):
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
for name, src in (('left_out.txt', SP / 'lrs' / SUBSTAGE / 'left_out.txt'), ('NOTES.txt', SP / 'lrs' / SUBSTAGE / 'NOTES.txt'),
                  ('MANIFEST.txt', SP / 'lrs' / SUBSTAGE / 'MANIFEST.txt'),
                  ('stage_map.tsv', SP / 'lrs' / ('stage_map_%s.tsv' % SUBSTAGE.split('_')[1]))):
    if name == 'NOTES.txt' and not src.is_file():
        continue  # optional: the subagent's notes on its staging tree, if it wrote any
    plan.append((PR + 'subagent_staging/' + name, src))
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
print('staged files: %d (session map %d, nanoda %d, subagent tree %d, report 1) + the manifest' % (
    len(plan), len(M), sum(1 for d in dsts if d.startswith(EV + 'nanoda/')), nsub))
print('manifest lines: %d (staged %d + already placed %d: %d source and record files, %d files in the evidence folder)' % (
    len(rows), len(plan), len(PLACED) + len(ev_now), len(PLACED), len(ev_now)))
print('bytes staged: %d | manifest sha256 %s' % (sum(r[1] for r in rows[:0]) + sum((root / d).stat().st_size for d in dsts), sha(man)))
print('staging root:', root)
