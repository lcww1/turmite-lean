"""Text processing and byte copies only (Phase 4, Task B): the staging tree of the subagent's work, in scratch.

  python3 -I make_stage.py files     # generated sources, the privacy scan, every copy except the four logs
  python3 -I make_stage.py logs      # the four logs (each already closed by its line), then MANIFEST and left_out

Destinations lie under A/stage_1/place/ at their repository-relative paths below EV; every file is a byte copy of one
absolute scratch source (created exclusively, mode 644), listed in A/stage_map_1.tsv (path TAB source). Files this
script generates first (four summaries of the tracked-list checks, two digest listings, the record of the module
documentation edits) are written to A/stage_src/ and copied from there. Nothing under A/private/ is read except the
status files, whose untracked entries other than the milestone's are searched for (by whole path) in every file to be
staged; a file that holds one is left out. Starts no process; reads no file of the repository except the two modules
(for the edit record).
"""
import difflib
import hashlib
import os
import re
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/neh'
CK_OUT = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_checkout/docs/m2_north_edge_history_parity_outputs'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_record'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EV = 'docs/m2_north_edge_history_shortest_gap_evidence'
PLACE = A + '/stage_1/place'
SRC = A + '/stage_src'
MAP = A + '/stage_map_1.tsv'
MANIFEST = A + '/stage_1/MANIFEST.txt'
LEFT_OUT = A + '/stage_1/left_out.txt'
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
TRACKED = [('tracked_check_step8.txt', 'phase1', r'^step8 shasum -c start: (.*)$', r'^== step8 tracked check at: (.*)$'),
           ('tracked_check_phase1b.txt', 'phase1b', r'^phase1b step4 shasum -c start: (.*)$',
            r'^== phase1b step4 tracked check at: (.*)$'),
           ('tracked_check_phase2.txt', 'driver_development', r'^phase2 step5 shasum -c start: (.*)$',
            r'^== phase2 step5 tracked check at: (.*)$'),
           ('tracked_check_phase3.txt', 'runs_of_record', r'^phase3 step9 shasum -c start: (.*)$',
            r'^== step 9 tracked check at (.*)$')]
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
               'path_audit_out.txt', 'diff_cached_step8.txt', 'diff_stat_step8.txt'],
    'phase1b': ['build_ColumnHistory_3.txt', 'build_GapThreeCriterion_2.txt', 'lean_ColumnHistory_3.txt',
                'lean_GapThreeCriterion_2.txt', 'conform_out_3.txt', 'scan_2.txt', 'path_audit_out_2.txt',
                'diff_cached_phase1b.txt', 'diff_stat_phase1b.txt'],
    'driver_development': ['make_driver.py', 'make_driver_out_1.txt', 'driver_replacements.txt', 'driver_diff.txt',
                           'driver_diff_2.txt', 'expected_theorem_statements.txt',
                           'expected_theorem_statements_stderr.txt', 'dev_run_1.txt',
                           'dev_evidence_1_listing_before_controls.txt', 'dev_inventory.py', 'dev_inventory_1.txt'],
    'controls': ['make_controls.py', 'make_controls_extra.py', 'controls_prepare_out.txt'],
    'runs_of_record': ['record_parity_table.txt', 'record_parity_output_diff.txt', 'record_parity_summary.txt',
                       'record_f2f3_table.txt', 'record_trc_table.txt', 'record_lrs_table.txt', 'record_sss_table.txt',
                       'record_fcv_table.txt', 'record_ags_table.txt', 'record_neh_table.txt',
                       'record_build_summary.txt', 'record_step4_checkout.txt', 'record_step9_state.txt',
                       'fresh_1_pd.txt', 'fresh_2_ck_docs.txt', 'fresh_3_repo_docs.txt', 'fresh_4_lsfiles.txt',
                       'fresh_5_ck_status.txt', 'fresh_6_rec.txt', 'fresh_7_destinations.txt', 'frozen_check.py',
                       'frozen_step0_repo.txt', 'frozen_step0_checkout.txt', 'frozen_step4_repo.txt',
                       'frozen_step4_checkout.txt', 'frozen_step9_repo.txt', 'frozen_step9_checkout.txt',
                       'phase3_plan_notes.txt', 'phase3_plan_notes_2.txt', 'handback3_draft_text.txt'],
    'phase4': ['phase4_step0_preflight.txt', 'frozen_p4_step0_repo.txt', 'p4_gather_runs.py', 'p4_runs_summary.txt',
               'p4_controls_digest.py', 'p4_controls_digest.txt', 'p4_helper_compare.py', 'p4_helper_compare_out.txt',
               'p4_checks_1.txt', 'p4_checks_2.txt', 'p4_checks_3.txt', 'p4_checks_4.txt', 'make_stage.py'],
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dest_name(name):
    return name + '.txt' if name.endswith(('.lean', '.olean', '.ilean', '.ndjson')) else name


def write_new(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'x', encoding='utf-8') as handle:
        handle.write(text)


def generate_sources():
    clock = open(A + '/clock.txt', encoding='utf-8').read()
    steps = open(A + '/steps_log.txt', encoding='utf-8').read()
    made = []
    for listing, _group, start_pattern, end_pattern in TRACKED:
        data = open(f'{A}/{listing}', 'rb').read()
        lines = data.decode('utf-8').split('\n')
        if lines and lines[-1] == '':
            lines = lines[:-1]
        ok = sum(1 for line in lines if line.endswith(': OK'))
        start = re.search(start_pattern, clock, re.M)
        end = re.search(end_pattern, steps, re.M)
        text = '\n'.join([
            f'Summary of the full listing {A}/{listing} (not placed), written by make_stage.py.',
            'command: shasum -c with sha256 over /private/tmp/claude-501/s/287161708042/scratchpad/baseline_neh/'
            'tracked.sha256 (11,732 lines), run from /Users/liamwelsh/Claude/turmite-lean, its output redirected to '
            f'{A}/{listing}; the exact text of the command is not in the subagent\'s logs, which record this form',
            f'start (clock.txt): {start.group(1) if start else "NOT FOUND"}',
            f'end (steps_log.txt, the line written right after the run): {end.group(1) if end else "NOT FOUND"}',
            f'lines: {len(lines)}', f'lines ending in ": OK": {ok}', f'other lines: {len(lines) - ok}',
            f'sha256 of the full listing: {sha(data)}', f'size of the full listing: {len(data)} bytes']) + '\n'
        name = listing.replace('.txt', '_summary.txt')
        write_new(f'{SRC}/{name}', text)
        made.append(name)
    rows = []
    for name in sorted(os.listdir(A + '/dev_evidence_1')):
        data = open(f'{A}/dev_evidence_1/{name}', 'rb').read()
        rows.append(f'{sha(data)}  {len(data)}  dev_evidence_1/{name}')
    write_new(SRC + '/dev_evidence_1_digests.txt',
              f'Digest listing of {A}/dev_evidence_1, the development destination of the new driver (its files are not '
              'placed: the run of record holds the same bytes), written by make_stage.py: sha256, size, path\n'
              + '\n'.join(rows) + '\n')
    made.append('dev_evidence_1_digests.txt')
    rows = []
    for entry in sorted(os.listdir(A + '/controls')):
        root = f'{A}/controls/{entry}'
        if os.path.isdir(root):
            for directory, _subdirs, files in sorted(os.walk(root)):
                for name in sorted(files):
                    data = open(f'{directory}/{name}', 'rb').read()
                    rows.append(f'{sha(data)}  {len(data)}  {os.path.relpath(directory + "/" + name, A + "/controls")}')
    write_new(SRC + '/controls_inputs_digests.txt',
              f'Digest listing of the control inputs (the altered copies in the subdirectories of {A}/controls, not '
              'placed), written by make_stage.py: sha256, size, path relative to the controls folder\n'
              + '\n'.join(rows) + '\n')
    made.append('controls_inputs_digests.txt')
    record = [f'Record of the documentation edits of the two modules after their first placement, written by '
              'make_stage.py: a unified diff of each scratch draft as first placed against the final module.']
    for draft, module in [('draft_ColumnHistory.lean', 'ColumnHistory.lean'),
                          ('draft_GapThreeCriterion.lean', 'GapThreeCriterion.lean')]:
        before = open(f'{A}/{draft}', encoding='utf-8').read().splitlines(keepends=True)
        final_path = f'{REPO}/TurmiteLean/Highways/PlateauNorthEdgeHistory/{module}'
        after = open(final_path, encoding='utf-8').read().splitlines(keepends=True)
        record.append(''.join(difflib.unified_diff(before, after, fromfile=f'{A}/{draft} (as first placed)',
                                                   tofile=final_path)))
    write_new(SRC + '/module_doc_edit_record.txt', '\n'.join(record) + '\n')
    made.append('module_doc_edit_record.txt')
    return made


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


def plan(generated):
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
    group_of = {listing.replace('.txt', '_summary.txt'): group for listing, group, _s, _e in TRACKED}
    group_of.update({'dev_evidence_1_digests.txt': 'driver_development', 'controls_inputs_digests.txt': 'controls',
                     'module_doc_edit_record.txt': 'phase1b'})
    entries += [(f'{SUB}/{group_of[name]}/{name}', f'{SRC}/{name}') for name in generated]
    return entries


def copy(entries, map_mode):
    with open(MAP, map_mode, encoding='utf-8') as handle:
        for dest, source in entries:
            assert not source.startswith(PRIVATE), source
            assert re.fullmatch(r'[A-Za-z0-9_./-]+', dest) and not re.search(r'report|finding', dest, re.I), dest
            assert not os.path.islink(source) and os.path.isfile(source), source
            target = f'{PLACE}/{dest}'
            os.makedirs(os.path.dirname(target), exist_ok=True)
            data = open(source, 'rb').read()
            with open(target, 'xb') as out:
                out.write(data)
            os.chmod(target, 0o644)
            handle.write(f'{dest}\t{source}\n')


def files_mode():
    generated = generate_sources()
    entries = plan(generated)
    missing = [source for _dest, source in entries if not os.path.isfile(source) or os.path.islink(source)]
    if missing:
        sys.exit('missing sources, nothing copied: ' + ' '.join(missing))
    names = private_names()
    held = []
    for dest, source in entries:
        text = open(source, 'rb').read().decode('utf-8', errors='replace')
        hits = sum(1 for name in names if re.search(pattern(name), text))
        if hits:
            held.append((dest, source, hits))
    if held:
        for dest, source, hits in held:
            print(f'HOLDS {hits} untracked name(s) of the author: {source} (not copied)')
        sys.exit(1)
    copy(entries, 'x')
    print(f'private names searched: {len(names)}; files holding one: 0; files copied: {len(entries)}')


def logs_mode():
    entries = [(f'{SUB}/logs/{name}', f'{A}/{name}') for name in LOGS]
    names = private_names()
    for dest, source in entries:
        text = open(source, encoding='utf-8').read()
        assert not any(re.search(pattern(name), text) for name in names), source
    copy(entries, 'a')
    placed = []
    for line in open(MAP, encoding='utf-8'):
        dest, source = line.rstrip('\n').split('\t')
        data = open(f'{PLACE}/{dest}', 'rb').read()
        assert data == open(source, 'rb').read(), dest
        placed.append(f'{sha(data)}  {len(data)}  {dest}  {source}')
    write_new(MANIFEST, '\n'.join(placed) + '\n')
    staged = {line.rstrip('\n').split('\t')[1] for line in open(MAP, encoding='utf-8')}
    left = []
    for directory, subdirs, files in os.walk(A):
        subdirs.sort()
        for name in sorted(files):
            path = f'{directory}/{name}'
            if path in staged or path.startswith(A + '/stage_1/'):
                continue
            if path.startswith(PRIVATE):
                why = 'status outputs that name the author\'s untracked files: never staged'
            elif re.fullmatch(re.escape(A) + r'/tracked_check_(step8|phase1b|phase2|phase3)\.txt', path):
                why = 'full listing of a shasum -c run over the tracked list: its _summary file is placed instead'
            elif path.startswith(A + '/dev_evidence_1/'):
                why = 'file of the development destination: dev_evidence_1_digests.txt is placed instead (the run of ' \
                      'record holds the same bytes)'
            elif path.startswith(A + '/controls/'):
                why = 'altered copy used as a control input: controls_inputs_digests.txt is placed instead'
            elif path.startswith((A + '/text_src/', A + '/final/')):
                why = 'source, version or check of the main text: added in a later phase, not now'
            elif path == MAP:
                why = 'the map of this staging tree (staging metadata)'
            else:
                why = 'UNEXPLAINED'
            left.append(f'{path}  {why}')
    write_new(LEFT_OUT, 'Left out of the staging tree, by make_stage.py: path, reason\n' + '\n'.join(left) + '\n')
    empty = [entry for entry in placed if entry.split('  ')[1] == '0']
    print(f'files placed: {len(placed)}; bytes: {sum(int(entry.split("  ")[1]) for entry in placed)}; '
          f'empty placed files: {len(empty)}; left out: {len(left)}; unexplained: '
          f'{sum(1 for line in left if line.endswith("UNEXPLAINED"))}')
    for entry in empty:
        print('EMPTY:', entry.split('  ')[2])
    for line in left:
        if line.endswith('UNEXPLAINED'):
            print(line)


if __name__ == '__main__':
    if sys.argv[1:] == ['files']:
        files_mode()
    elif sys.argv[1:] == ['logs']:
        logs_mode()
    else:
        sys.exit('usage: make_stage.py files|logs')
