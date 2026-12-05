#!/usr/bin/env python3
"""Orchestrator (the top-right footprint cell and first contact): build the staging tree of the milestone's files that
are not yet in the repository, in scratch, and the evidence manifest.

usage: python3 -I stage_trf.py list
       python3 -I stage_trf.py listall      (every destination of the session's map with its source's file name)
       python3 -I stage_trf.py write <N> <report source file> <the subagent's stage folder name: stage_<k>>

`list` prints the session's own map (destination, source), the missing sources and the naming faults, and writes
nothing. `write` creates SP/trf_stage_<N>/place/ (which must not exist) and copies into it, at repository-relative
paths: (1) the session's files of the map below; (2) the session's staged nanoda evidence (SP/trf_orch_evidence/nanoda);
(3) the subagent's staging tree (SP/trf/stage_<k>/place), file by file, where its folder subagent/rep/ is placed as
subagent/report/ (its map and manifest give that destination; it may not create a scratch folder of that name), each
file checked against the subagent's own MANIFEST.txt (sha256 and size); (3b) the subagent's staging records (its
left-out list, notes, manifest and map) under process/subagent_staging/; (4) the report. It refuses a destination that
exists in the repository or is claimed twice, a name outside [A-Za-z0-9_.-], a forbidden suffix (.lean, .olean,
.ilean, .ndjson) under docs/, and a link. Then it writes the evidence manifest MANIFEST.sha256 (one line per file:
sha256, two spaces, size in bytes, two spaces, repository-relative path) for EVERY file of the milestone except the
manifest itself: the staged files and the files already placed in the repository (the verbatim record, the module,
the five driver files, the fourteen outputs of the accepted verifier's run). Copies are byte copies with mode 644.
No file content is displayed."""
import hashlib, os, pathlib, re, shutil, sys

SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
REPO = pathlib.Path('/Users/liamwelsh/Claude/turmite-lean')
R = SP / 'review_trf'
X = SP / 'trf_orch_stage_inputs'
EV = 'docs/m2_top_right_cell_first_contact_evidence/'
REPORT = 'docs/m2_top_right_cell_first_contact_report.md'
PLACED = ['docs/m2_top_right_cell_first_contact_instruction_verbatim.md',
          'TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean',
          'scripts/plateau_top_right_cell/KernelAudit.lean', 'scripts/plateau_top_right_cell/TheoremStatements.lean',
          'scripts/plateau_top_right_cell/check_outputs.py', 'scripts/plateau_top_right_cell/expected_theorem_statements.txt',
          'scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh']
BAD = ('.lean', '.olean', '.ilean', '.ndjson')

OC, PR = EV + 'orchestrator_checks/', EV + 'process/'
M = []


def add(dst, src):
    M.append((dst, pathlib.Path(src)))


for name, src in (
        ('targets_fixed.lean.txt', R / 'targets_fixed.lean'), ('targets_fixed_out.txt', R / 'targets_fixed_out.txt'),
        ('make_conform_orch.py', R / 'make_conform_orch.py'), ('conform_orch.lean.txt', R / 'conform_orch.lean'),
        ('conform_orch_out.txt', R / 'conform_orch_out.txt'), ('pp_compare.py', R / 'pp_compare.py'),
        ('pp_compare_output.txt', X / 'pp_compare_output.txt'),
        ('signatures_vs_targets_trf.py', R / 'signatures_vs_targets_trf.py'),
        ('signatures_vs_targets_output_record.txt', R / 'signatures_vs_targets_output_record.txt'),
        ('signatures_vs_targets_output_expected_file.txt', R / 'signatures_vs_targets_output_expected_file.txt'),
        ('driver_vs_model.py', R / 'driver_vs_model.py'), ('driver_vs_model_output.txt', R / 'driver_vs_model_output.txt'),
        ('driver_vs_model_output_first_filter_dropped_comment_lines_superseded.txt',
         R / 'driver_vs_model_output_first_filter_dropped_comment_lines_superseded.txt'),
        ('make_my_sample_trf.py', R / 'make_my_sample_trf.py'), ('my_checker_sample_trf.py', R / 'my_checker_sample_trf.py'),
        ('my_checker_sample_output_1.txt', R / 'my_checker_sample_output_1.txt'),
        ('my_checker_run_on_record_output.txt', R / 'my_checker_run_on_record_output.txt'),
        ('outputs_identity_check_trf.py', R / 'outputs_identity_check_trf.py'),
        ('outputs_identity_check_output.txt', R / 'outputs_identity_check_output.txt'),
        ('record_run_writes_check_trf.sh.txt', R / 'record_run_writes_check_trf.sh'),
        ('record_run_writes_check_run1_output.txt', R / 'record_run_writes_check_run1_output.txt'),
        ('record_run_writes_check_runs2_3_output.txt', R / 'record_run_writes_check_runs2_3_output.txt'),
        ('no_eval_check_trf.sh.txt', R / 'no_eval_check_trf.sh'), ('no_eval_check_output.txt', R / 'no_eval_check_output.txt'),
        ('no_eval_check_output_first_list_without_my_sample_folder_superseded.txt',
         R / 'no_eval_check_output_first_list_without_my_sample_folder_superseded.txt'),
        ('no_eval_check_output_second_list_scripts_part_without_my_sample_folder_superseded.txt',
         R / 'no_eval_check_output_second_list_scripts_part_without_my_sample_folder_superseded.txt'),
        ('no_eval_check_before_placement_output.txt', X / 'no_eval_check_before_placement_output.txt'),
        ('lean_files_no_replay.txt', R / 'lean_files_no_replay.txt'), ('where_decl.py', R / 'where_decl.py'),
        ('passages_cite_check_trf.py', R / 'passages_cite_check_trf.py'),
        ('passages_cite_check_output.txt', X / 'passages_cite_check_output.txt'),
        ('passages_v4_cite_check_output.txt', R / 'passages_v4_cite_check_output.txt'),
        ('declaration_name_search_trf.sh.txt', R / 'declaration_name_search_trf.sh'),
        ('declaration_name_search_output.txt', R / 'declaration_name_search_output.txt'),
        ('declaration_name_search_output_first_version_with_arc_counts_superseded.txt',
         R / 'declaration_name_search_output_first_version_with_arc_counts_superseded.txt'),
        ('check_subagent_stage_trf.py', R / 'check_subagent_stage_trf.py'),
        ('check_subagent_stage_1_output.txt', R / 'check_subagent_stage_1_output.txt'),
        ('check_subagent_stage_2_output.txt', R / 'check_subagent_stage_2_output.txt'),
        ('olean_bytes_compare_output.txt', X / 'olean_bytes_compare_output.txt'),
        ('passages_v5_cite_check_output.txt', R / 'passages_v5_cite_check_output.txt'),
        ('main_text_check_output_v2.txt', X / 'main_text_check_output_v2.txt'),
        ('check_subagent_stage_final_output.txt', X / 'check_subagent_stage_final_output.txt'),
        ('main_text_check_output_v1.txt', X / 'main_text_check_output_v1.txt'),
        ('privacy_counts_trf.py', R / 'privacy_counts_trf.py'),
        ('main_text_check_trf.py', R / 'main_text_check_trf.py'),
        ('main_text_check_output.txt', X / 'main_text_check_output.txt'),
        ('untracked_list_digest.txt', X / 'untracked_list_digest.txt'),
        ('check_subagent_stage_3_output.txt', R / 'check_subagent_stage_3_output.txt'),
        ('check_subagent_stage_4_output.txt', R / 'check_subagent_stage_4_output.txt'),
        ('subagent_process_commands_trf.py', R / 'subagent_process_commands_trf.py'),
        ('subagent_process_commands_output.txt', X / 'subagent_process_commands_output.txt'),
        ('my_process_commands_trf.py', R / 'my_process_commands_trf.py'),
        ('my_process_commands_output.txt', X / 'my_process_commands_output.txt'),
        ('check_before_final_placement_output.txt', X / 'check_before_final_placement_output.txt'),
        ('check_at_launch_output.txt', X / 'check_at_launch_output.txt')):
    add(OC + name, src)
for p in sorted(X.glob('check_after_phase*_output.txt')):
    add(OC + p.name, p)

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
        ('extract_commission_trf.py', R / 'extract_commission_trf.py'), ('header_template_trf.md', R / 'header_template_trf.md'),
        ('adapt_tools_trf.py', R / 'adapt_tools_trf.py'), ('stage_trf.py', R / 'stage_trf.py'),
        ('stage_nanoda.py', R / 'stage_nanoda.py'), ('verify_commit_trf.py', R / 'verify_commit_trf.py'),
        ('compare_placed_trf.py', R / 'compare_placed_trf.py'),
        ('briefs/brief_phase1.md', SP / 'trf_inputs_open/brief_trf.md'),
        ('briefs/brief_phase2.md', SP / 'trf_inputs_phase2/brief_trf_phase2.md'),
        ('briefs/brief_phase3.md', SP / 'trf_inputs_phase3/brief_trf_phase3.md'),
        ('briefs/brief_phase4.md', SP / 'trf_inputs_phase4/brief_trf_phase4.md'),
        ('briefs/session_figures_phase4.txt', SP / 'trf_inputs_phase4/session_figures.txt'),
        ('briefs/my_failures_to_phase4.txt', SP / 'trf_inputs_phase4/my_failures.txt'),
        ('briefs/replacement_passages_phase4.md', SP / 'trf_inputs_phase4/replacement_passages.md'),
        ('session_text_versions/replacement_passages_v1_draft.md', R / 'replacement_passages_DRAFT_v1.md'),
        ('session_text_versions/replacement_passages_v2.md', R / 'replacement_passages_v2.md'),
        ('session_text_versions/replacement_passages_v3.md', R / 'replacement_passages_v3.md')):
    add(PR + name, src)
for d in sorted(SP.glob('trf_inputs_phase[5-9]*')) + sorted(SP.glob('trf_inputs_commit')):
    for p in sorted(d.iterdir()):
        if p.is_file():
            add(PR + 'briefs/' + d.name.replace('trf_inputs_', '') + '/' + p.name, p)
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
root = SP / ('trf_stage_%s' % N) / 'place'
assert not root.parent.exists(), 'staging root exists'
plan = list(M)
nan = SP / 'trf_orch_evidence/nanoda'
for p in sorted(nan.rglob('*')):
    assert not p.is_symlink()
    if p.is_file():
        plan.append((EV + 'nanoda/' + p.relative_to(nan).as_posix(), p))
sub = SP / 'trf' / SUBSTAGE / 'place'
subman = {}
for l in open(SP / 'trf' / SUBSTAGE / 'MANIFEST.txt', encoding='utf-8'):
    f = re.split(r'\s{2,}|\t', l.rstrip('\n'))
    if len(f) >= 3:
        subman[f[2].strip()] = (f[0], int(f[1]))
nsub = 0
for p in sorted(sub.rglob('*')):
    assert not p.is_symlink(), 'link in the subagent tree'
    if p.is_file():
        d = p.relative_to(sub).as_posix()
        if d.startswith(EV + 'subagent/rep/'):
            d = EV + 'subagent/report/' + d[len(EV + 'subagent/rep/'):]
        assert d in subman and subman[d] == (sha(p), p.stat().st_size), 'not as in the subagent manifest: %s' % d
        plan.append((d, p)); nsub += 1
assert nsub == len(subman), 'the subagent manifest lists %d files, its tree holds %d' % (len(subman), nsub)
for name, src in (('left_out.txt', SP / 'trf' / SUBSTAGE / 'left_out.txt'), ('NOTES.txt', SP / 'trf' / SUBSTAGE / 'NOTES.txt'),
                  ('MANIFEST.txt', SP / 'trf' / SUBSTAGE / 'MANIFEST.txt'),
                  ('stage_map.tsv', SP / 'trf' / ('stage_map_%s.tsv' % SUBSTAGE.split('_')[1]))):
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
