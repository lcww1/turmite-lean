"""Text processing and byte copies only (Phase 6, Task C): the third staging tree of the subagent's work, in scratch.

  python3 -I make_stage_3.py files     # the privacy scan and the collision test, every copy except the four logs
  python3 -I make_stage_3.py logs      # the four logs (each already closed by its line), then MANIFEST, left_out and
                                       # the list of empty files with their reasons

Made from make_stage_2.py (stage_2 stays as it is, as stage_1 does) by asserted replacements, with three changes:
EV/subagent/report/ holds the files that show how the report's third version was built (the generator, its one
template, the checks and their outputs on the third version, the two claims lists, the diffs of the first to the
second and of the second to the third version, and the first and second versions themselves); EV/subagent/phase5/
keeps its files; EV/subagent/phase6/ holds this script, the preflight, state-check and name-check files of Phase 6,
and the two checks of Phase 6 that the third version and hand-back 6 rest on (the comparison of the two versions of
the session's example files outside their doc comments; the checks of the session's second figures addendum). Every
destination is tested against the session's staging listing of Phase 6: none may equal one of its destinations.
Starts no process.
"""
import hashlib
import os
import re
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/neh'
P6 = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_phase6'
CK_OUT = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_checkout/docs/m2_north_edge_history_parity_outputs'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_record'
EV = 'docs/m2_north_edge_history_shortest_gap_evidence'
PLACE = A + '/stage_3/place'
SRC = A + '/stage_src'
MAP = A + '/stage_map_3.tsv'
MANIFEST = A + '/stage_3/MANIFEST.txt'
LEFT_OUT = A + '/stage_3/left_out.txt'
EMPTY = A + '/stage_3/empty_files.txt'
PRIVATE = A + '/private/'
LOGS = ['clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt']
SUB = EV + '/subagent'
MILESTONE = ('TurmiteLean/Highways/PlateauNorthEdgeHistory/', 'docs/m2_north_edge_history',
             'scripts/plateau_north_edge_history/')
RUNS = [('f2f3', 'focused_f2_f3', 'focused_f2_f3'), ('trc', 'focused_top_right_cell', 'focused_top_right_cell'),
        ('lrs', 'focused_lower_row_separation', 'focused_lower_row_separation'),
        ('sss', 'focused_south_support_side', 'focused_south_support_side'),
        ('fcv', 'focused_first_contact_visit_count', 'focused_first_contact_visit_count'),
        ('ags', 'focused_all_gap_sharing', 'focused_all_gap_sharing'),
        ('neh', 'focused_north_edge_history', 'focused')]
GROUPS = {
    'phase1': ['probe1.lean', 'probe1_out.txt', 'draft_ColumnHistory.lean', 'draft_ColumnHistory_out_1.txt',
               'draft_ColumnHistory_check.lean', 'draft_ColumnHistory_check_out_1.txt', 'draft_GapThreeCriterion.lean',
               'draft_GapThreeCriterion_out_1.txt', 'draft_GapThreeCriterion_out_2.txt',
               'draft_GapThreeCriterion_check.lean', 'draft_GapThreeCriterion_check_out_1.txt', 'mk_check1.py',
               'mk_check2.py', 'build_ColumnHistory.txt', 'build_ColumnHistory_2.txt', 'build_GapThreeCriterion.txt',
               'build_repository.txt', 'lean_ColumnHistory.txt', 'lean_ColumnHistory_2.txt',
               'lean_GapThreeCriterion.txt', 'conform_head.lean', 'conform_attempt1.lean', 'conform.lean',
               'mk_conform.py', 'conform_out.txt', 'conform_out_2.txt', 'inventory.lean', 'inventory_out.txt',
               'inventory_out_2.txt', 'scan_modules.py', 'scan_draft_ColumnHistory_1.txt',
               'scan_draft_GapThreeCriterion_1.txt', 'scan_pre_place_2.txt', 'scan.txt', 'path_audit.py',
               'path_audit_out.txt', 'diff_cached_step8.txt', 'diff_stat_step8.txt',
               'stage_src/tracked_check_step8_summary.txt'],
    'phase1b': ['build_ColumnHistory_3.txt', 'build_GapThreeCriterion_2.txt', 'lean_ColumnHistory_3.txt',
                'lean_GapThreeCriterion_2.txt', 'conform_out_3.txt', 'scan_2.txt', 'path_audit_out_2.txt',
                'diff_cached_phase1b.txt', 'diff_stat_phase1b.txt', 'stage_src/tracked_check_phase1b_summary.txt',
                'stage_src/module_doc_edit_record.txt'],
    'driver_development': ['make_driver.py', 'make_driver_out_1.txt', 'driver_replacements.txt', 'driver_diff.txt',
                           'driver_diff_2.txt', 'expected_theorem_statements.txt',
                           'expected_theorem_statements_stderr.txt', 'dev_run_1.txt',
                           'dev_evidence_1_listing_before_controls.txt', 'dev_inventory.py', 'dev_inventory_1.txt',
                           'stage_src/dev_evidence_1_digests.txt', 'stage_src/tracked_check_phase2_summary.txt'],
    'controls': ['make_controls.py', 'make_controls_extra.py', 'controls_prepare_out.txt',
                 'stage_src/controls_inputs_digests.txt'],
    'runs_of_record': ['record_parity_table.txt', 'record_parity_output_diff.txt', 'record_parity_summary.txt',
                       'record_f2f3_table.txt', 'record_trc_table.txt', 'record_lrs_table.txt', 'record_sss_table.txt',
                       'record_fcv_table.txt', 'record_ags_table.txt', 'record_neh_table.txt',
                       'record_build_summary.txt', 'record_step4_checkout.txt', 'record_step9_state.txt',
                       'fresh_1_pd.txt', 'fresh_2_ck_docs.txt', 'fresh_3_repo_docs.txt', 'fresh_4_lsfiles.txt',
                       'fresh_5_ck_status.txt', 'fresh_6_rec.txt', 'fresh_7_destinations.txt', 'frozen_check.py',
                       'frozen_step0_repo.txt', 'frozen_step0_checkout.txt', 'frozen_step4_repo.txt',
                       'frozen_step4_checkout.txt', 'frozen_step9_repo.txt', 'frozen_step9_checkout.txt',
                       'phase3_plan_notes.txt', 'phase3_plan_notes_2.txt', 'handback3_draft_text.txt',
                       'stage_src/tracked_check_phase3_summary.txt'],
    'phase4': ['phase4_step0_preflight.txt', 'frozen_p4_step0_repo.txt', 'p4_gather_runs.py', 'p4_runs_summary.txt',
               'p4_controls_digest.py', 'p4_controls_digest.txt', 'p4_helper_compare.py', 'p4_helper_compare_out.txt',
               'p4_checks_1.txt', 'p4_checks_2.txt', 'p4_checks_3.txt', 'p4_checks_4.txt', 'make_stage.py',
               'phase4_step5_state.txt', 'frozen_p4_step5_repo.txt'],
    'phase5': ['phase5_expected_inputs.sha256', 'phase5_step0_preflight.txt', 'frozen_p5_step0_repo.txt',
               'p5_names_check.py', 'p5_names_check_out.txt', 'phase5_step4_state.txt', 'frozen_p5_step4_repo.txt',
               'make_stage_2.py'],
    'phase6': ['phase6_expected_inputs.sha256', 'phase6_step0_preflight.txt', 'frozen_p6_step0_repo.txt',
               'p6_names_check.py', 'p6_names_check_out.txt', 'p6_lean_comment_compare.py',
               'p6_lean_comment_compare_out.txt', 'p6_addendum2_checks.py', 'p6_addendum2_checks_out.txt',
               'phase6_step4_state.txt', 'frozen_p6_step4_repo.txt', 'make_stage_3.py'],
    'report': ['text_src/gen_main_text.py', 'text_src/main_text_v3_b.tmpl', 'text_src/quote_check.py',
               'text_src/cite_check.py', 'text_src/text_stats.py', 'text_src/classify_claims.py',
               'final/quote_check_main_text_v3_out.txt', 'final/cite_check_main_text_v3_out.txt',
               'final/text_stats_main_text_v3_out.txt', 'final/text_scan_main_text_v3_out.txt',
               'final/claims_v3_raw.txt', 'final/claims_v3.txt', 'final/diff_v1_to_v2.txt', 'final/diff_v2_to_v3.txt',
               'final/main_text_v1.md', 'final/main_text_v2.md'],
}
EMPTY_REASONS = [
    (r'/diff_(cached|stat)_', 'the output of a git diff of the tracked files (staged or worktree): empty, as there was no '
                              'difference'),
    (r'expected_theorem_statements_stderr', 'the standard error of the Lean run that printed the expected statements: '
                                            'empty'),
    (r'/controls/C[0-9]', 'the standard output or standard error of one control invocation: that stream was empty'),
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dest_name(name):
    base = name.split('/')[-1]
    return base + '.txt' if base.endswith(('.lean', '.olean', '.ilean', '.ndjson')) else base


def write_new(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'x', encoding='utf-8') as handle:
        handle.write(text)


def private_names():
    names = set()
    for name in os.listdir(PRIVATE):
        for line in open(PRIVATE + name, encoding='utf-8', errors='replace'):
            if line.startswith('?? '):
                path = line[3:].rstrip('\n').strip().strip('"')
                if path and not path.startswith(MILESTONE):
                    names.add(path)
    return names


def pattern(name):
    tail = '' if name.endswith('/') else r'(?![\w.-])'
    return r'(?<![\w.-])' + re.escape(name) + tail


def session_destinations():
    names = set()
    part = 0
    for line in open(P6 + '/session_staging_listing.txt', encoding='utf-8'):
        line = line.rstrip('\n')
        if line.startswith('Part 1'):
            part = 1
        elif line.startswith('Part 2'):
            part = 2
        elif line.startswith('Part 3'):
            part = 3
        if not line or line.startswith(('Part', '(', 'THE ')) or line.startswith('    '):
            continue
        first = line.split('\t')[0].strip()
        if part == 2:
            names.add('nanoda/' + first)
        elif part in (1, 3) and re.fullmatch(r'[A-Za-z0-9_./-]+', first):
            names.add(first)
    return names


def plan():
    entries = []
    outputs = sorted(os.listdir(CK_OUT))
    assert len(outputs) == 14, outputs
    entries += [(f'{EV}/{name}', f'{CK_OUT}/{name}') for name in outputs]
    entries += [(f'{EV}/verify_parity_output.txt', f'{A}/record_parity_run.txt'),
                (f'{EV}/parity_run/start.txt', f'{A}/record_parity_start.txt'),
                (f'{EV}/parity_run/end.txt', f'{A}/record_parity_exit.txt')]
    for tag, rec_dir, ev_dir in RUNS:
        names = sorted(os.listdir(f'{REC}/{rec_dir}'))
        assert len(names) == 5, (rec_dir, names)
        entries += [(f'{EV}/{ev_dir}/{name}', f'{REC}/{rec_dir}/{name}') for name in names]
        entries += [(f'{EV}/{ev_dir}_run/start.txt', f'{A}/record_{tag}_start.txt'),
                    (f'{EV}/{ev_dir}_run/end.txt', f'{A}/record_{tag}_exit.txt'),
                    (f'{EV}/{ev_dir}_run/focused_run_output.txt', f'{A}/record_{tag}_run.txt')]
    entries += [(f'{EV}/repository_build_run/start.txt', f'{A}/record_build_start.txt'),
                (f'{EV}/repository_build_run/end.txt', f'{A}/record_build_exit.txt'),
                (f'{EV}/repository_build_run/build_output.txt', f'{A}/record_build_run.txt')]
    for group, names in GROUPS.items():
        entries += [(f'{SUB}/{group}/{dest_name(name)}', f'{A}/{name}') for name in names]
    for name in sorted(os.listdir(A + '/controls')):
        if os.path.isfile(f'{A}/controls/{name}'):
            entries.append((f'{SUB}/controls/{dest_name(name)}', f'{A}/controls/{name}'))
    return entries


def check_dest(dest):
    assert re.fullmatch(r'[A-Za-z0-9_./-]+', dest), dest
    assert not dest.endswith(('.lean', '.olean', '.ilean', '.ndjson')), dest
    relative = dest[len(EV) + 1:]
    words = relative.replace('subagent/report/', 'subagent/', 1)
    assert not re.search(r'report|finding', words, re.I), dest


def copy(entries, map_mode):
    with open(MAP, map_mode, encoding='utf-8') as handle:
        for dest, source in entries:
            assert not source.startswith(PRIVATE), source
            check_dest(dest)
            assert not os.path.islink(source) and os.path.isfile(source), source
            target = f'{PLACE}/{dest}'
            os.makedirs(os.path.dirname(target), exist_ok=True)
            data = open(source, 'rb').read()
            with open(target, 'xb') as out:
                out.write(data)
            os.chmod(target, 0o644)
            handle.write(f'{dest}\t{source}\n')


def files_mode():
    entries = plan()
    missing = [source for _dest, source in entries if not os.path.isfile(source) or os.path.islink(source)]
    if missing:
        sys.exit('missing sources, nothing copied: ' + ' '.join(missing))
    dests = [dest for dest, _source in entries]
    assert len(dests) == len(set(dests)), 'a destination occurs twice'
    session = session_destinations()
    collisions = sorted(d[len(EV) + 1:] for d in dests if d[len(EV) + 1:] in session)
    if collisions:
        sys.exit('destinations equal to the session listing, nothing copied: ' + ' '.join(collisions))
    names = private_names()
    held = []
    for dest, source in entries:
        text = open(source, 'rb').read().decode('utf-8', errors='replace')
        hits = sum(1 for name in names if re.search(pattern(name), text))
        if hits:
            held.append((source, hits))
    if held:
        for source, hits in held:
            print(f'HOLDS {hits} untracked name(s) of the author: {source} (not copied)')
        sys.exit(1)
    copy(entries, 'x')
    print(f'session destinations read: {len(session)}; collisions: 0; private names searched: {len(names)}; '
          f'files holding one: 0; files copied: {len(entries)}')


def logs_mode():
    entries = [(f'{SUB}/logs/{name}', f'{A}/{name}') for name in LOGS]
    names = private_names()
    for _dest, source in entries:
        text = open(source, encoding='utf-8').read()
        assert not any(re.search(pattern(name), text) for name in names), source
    copy(entries, 'a')
    placed = []
    for line in open(MAP, encoding='utf-8'):
        dest, source = line.rstrip('\n').split('\t')
        data = open(f'{PLACE}/{dest}', 'rb').read()
        assert data == open(source, 'rb').read(), dest
        placed.append((dest, source, data))
    write_new(MANIFEST, ''.join(f'{sha(data)}  {len(data)}  {dest}  {source}\n' for dest, source, data in placed))
    empties = []
    for dest, _source, data in placed:
        if not data:
            reason = next((why for rule, why in EMPTY_REASONS if re.search(rule, dest)), 'NO REASON')
            empties.append(f'{dest}  {reason}')
    write_new(EMPTY, 'Empty files of the staging tree, each with the reason it is placed (evidence of an empty '
                     'output), by make_stage_3.py\n' + '\n'.join(empties) + '\n')
    staged = {source for _dest, source, _data in placed}
    left = []
    for directory, subdirs, files in os.walk(A):
        subdirs.sort()
        for name in sorted(files):
            path = f'{directory}/{name}'
            if path in staged or path.startswith((A + '/stage_3/', A + '/stage_2/', A + '/stage_1/')):
                continue
            if path.startswith(PRIVATE):
                why = 'status outputs that name the author\'s untracked files: never staged'
            elif re.fullmatch(re.escape(A) + r'/tracked_check_(step8|phase1b|phase2|phase3)\.txt', path):
                why = 'full listing of a shasum -c run over the tracked list: its _summary file is placed instead'
            elif path.startswith(A + '/dev_evidence_1/'):
                why = 'file of the development destination: dev_evidence_1_digests.txt is placed instead'
            elif path.startswith(A + '/controls/'):
                why = 'altered copy used as a control input: controls_inputs_digests.txt is placed instead'
            elif path == A + '/final/main_text_v3.md':
                why = 'the third version of the text: the session places the report from the final version'
            elif path.startswith(A + '/final/drafts/'):
                why = 'a draft or try of the text or of its checks'
            elif path.startswith(A + '/final/') and '_v1' in name:
                why = 'a check or claims list of the first version (the checks on the third version are placed)'
            elif path.startswith(A + '/final/') and '_v2' in name:
                why = ('a check or claims list of the second version (the checks on the third version are placed; '
                       'stage_2 holds these)')
            elif path.startswith(A + '/text_src/') and name.endswith('.tmpl'):
                why = 'a superseded template (the one template of the third version, main_text_v3_b.tmpl, is placed)'
            elif path.startswith(A + '/text_src/make_template_v'):
                why = 'a builder of the template from the superseded templates (the template itself is placed)'
            elif path in (A + '/stage_map_1.tsv', A + '/stage_map_2.tsv', MAP):
                why = 'the map of a staging tree (staging metadata; stage_1 and stage_2 stay as they are)'
            elif re.fullmatch(re.escape(A) + r'/p6_(log_facts|commit_facts|text_facts|stage3_prep)(_[0-9])?\.txt', path) or \
                    path == A + '/p6_stage2_log_sizes.txt':
                why = ('a bounded display of the subagent\'s logs, texts or trees for the re-reading of Phase 6 or for '
                       'this tree: what it showed is in hand-back 6')
            else:
                why = 'UNEXPLAINED'
            left.append(f'{path}  {why}')
    write_new(LEFT_OUT, 'Left out of the third staging tree, by make_stage_3.py: path, reason (the first two staging trees, '
                        f'{A}/stage_1 and {A}/stage_2, stay as they are and are not listed file by file)\n' + '\n'.join(left) + '\n')
    total = sum(len(data) for _d, _s, data in placed)
    folders = {}
    for dest, _source, _data in placed:
        folder = dest[len(EV) + 1:].rsplit('/', 1)[0] if '/' in dest[len(EV) + 1:] else '(root)'
        folders[folder] = folders.get(folder, 0) + 1
    print(f'files placed: {len(placed)}; bytes: {total}; empty placed files: {len(empties)} (without a reason: '
          f'{sum(1 for e in empties if e.endswith("NO REASON"))}); left out: {len(left)}; unexplained: '
          f'{sum(1 for line in left if line.endswith("UNEXPLAINED"))}')
    print('folders: ' + '; '.join(f'{name} {count}' for name, count in sorted(folders.items())))
    for line in left:
        if line.endswith('UNEXPLAINED'):
            print(line)


if __name__ == '__main__':
    if sys.argv[1:] == ['files']:
        files_mode()
    elif sys.argv[1:] == ['logs']:
        logs_mode()
    else:
        sys.exit('usage: make_stage_3.py files|logs')
