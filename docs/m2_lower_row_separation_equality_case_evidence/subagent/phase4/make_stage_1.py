"""Prepare the staging tree of Phase 4b (Task B) in scratch; nothing is placed (python3 -I; starts no process).

Usage: python3 -I make_stage_1.py plan | write
  plan   builds the list of destinations and checks it: names ([A-Za-z0-9_.-], no .lean/.olean/.ilean/.ndjson
         ending), sources (regular files, no links), no duplicate destination, every top-level file of the scratch
         folder either staged or named as left out, and the privacy rule (no staged file may contain an untracked
         entry of the author, read from the scratch status files under private/; only counts are printed, never an
         entry). It writes nothing.
  write  does the same, then writes the two digest listings dev_evidence_1_digests.txt and control_inputs_digests.txt
         (new files in the scratch folder), copies every file byte for byte to stage_1/place/<repository-relative
         path> with mode 644 (refusing to overwrite anything), checks each copy's digest, and writes stage_map_1.tsv
         (path TAB source), stage_1/MANIFEST.txt (sha256, size, path, source, separated by two spaces) and
         stage_1/left_out.txt.
"""

import hashlib
import os
import re
import stat
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs_record'
EV = 'docs/m2_lower_row_separation_equality_case_evidence'
STAGE = A + '/stage_1'
PLACE = STAGE + '/place'
MAP = A + '/stage_map_1.tsv'
DEV_DIGESTS = A + '/dev_evidence_1_digests.txt'
CONTROL_DIGESTS = A + '/control_inputs_digests.txt'
NAME = re.compile(r'^[A-Za-z0-9_.-]+$')
BAD_SUFFIX = ('.lean', '.olean', '.ilean', '.ndjson')
MILESTONE = re.compile(r'TurmiteLean/|scripts/|m2_lower_row')
GENERATED = {DEV_DIGESTS, CONTROL_DIGESTS}
LEFT_OUT_TOP = {  # top-level files of A that are not staged, with the reason
    A + '/assemble_main_text_v1.py': 'report',
    A + '/quote_check_main_text_v1.py': 'report',
    A + '/count_main_text_v1.py': 'report',
}
GROUPS = [
    ('logs', ['clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt']),
    ('phase1', ['build_TopRightCell.txt', 'build_repository.txt', 'dev_compile_1.txt', 'lean_TopRightCell.txt',
                'conform_template.lean', 'conform_template_out_1.txt', 'gen_conform.py', 'conform.lean',
                'conform_out.txt', 'inventory.lean', 'inventory_out.txt', 'scan_module.py', 'scan.txt',
                'shasum_tracked_check.txt']),
    ('phase1b_paper', ['paper_v1.md', 'paper_v1_template.md', 'paper_v1_template_b.md', 'paper_v1_draft1.md',
                       'paper_v1_draft2.md', 'paper_v1_draft3.md', 'paper_v1_draft4.md', 'assemble_paper_v1.py',
                       'quote_check_paper_v1.py', 'quote_check_paper_v1_out.txt']),
    ('driver_development', ['make_driver.py', 'driver_replacements.txt', 'driver_diff.txt', 'driver_diff_2.txt',
                            'expected_theorem_statements.txt', 'expected_theorem_statements_stderr.txt',
                            'dev_run_1.txt', 'dev_evidence_1_digests.txt', 'shasum_tracked_check_p2.txt']),
    ('controls', ['make_controls.py', 'controls_results.py', 'control_inputs_digests.txt']),
    ('runs_of_record', ['record_compare.py', 'record_table_parity.txt', 'record_table_f2f3.txt',
                        'record_table_trc.txt', 'record_table_lrs.txt', 'record_parity_output_compare.txt',
                        'p3_freshness.txt', 'handback3_notes.md', 'shasum_tracked_check_p3.txt']),
    ('phase4', ['make_stage_1.py']),
]


def sha256(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def regular(path):
    st = os.lstat(path)
    return stat.S_ISREG(st.st_mode) and not stat.S_ISLNK(st.st_mode)


def dest_name(name):
    return name + '.txt' if name.endswith(BAD_SUFFIX) else name


def build():
    m = [(EV + '/verify_parity_output.txt', A + '/record_parity_run.txt'),
         (EV + '/parity_run/start.txt', A + '/record_parity_start.txt'),
         (EV + '/parity_run/end.txt', A + '/record_parity_exit.txt')]
    for dest, recdir, tag in (('focused_f2_f3', 'focused_f2_f3', 'f2f3'),
                              ('focused_top_right_cell', 'focused_top_right_cell', 'trc'),
                              ('focused', 'focused_lower_row_separation', 'lrs')):
        names = sorted(os.listdir(REC + '/' + recdir))
        assert len(names) == 5, recdir
        for name in names:
            m.append((EV + '/' + dest + '/' + name, REC + '/' + recdir + '/' + name))
        m.append((EV + '/' + dest + '_run/start.txt', A + '/record_' + tag + '_start.txt'))
        m.append((EV + '/' + dest + '_run/end.txt', A + '/record_' + tag + '_exit.txt'))
        m.append((EV + '/' + dest + '_run/focused_run_output.txt', A + '/record_' + tag + '_run.txt'))
    for folder, names in GROUPS:
        for name in names:
            m.append((EV + '/subagent/' + folder + '/' + dest_name(name), A + '/' + name))
    for name in sorted(os.listdir(A + '/controls')):
        if regular(A + '/controls/' + name):
            m.append((EV + '/subagent/controls/' + dest_name(name), A + '/controls/' + name))
    return m


def untracked_entries():
    entries = set()
    for name in sorted(os.listdir(A + '/private')):
        if name.startswith('status_') and name.endswith('.txt'):
            for line in open(A + '/private/' + name, encoding='utf-8', errors='replace'):
                if line.startswith('?? '):
                    entry = line[3:].rstrip('\n').strip('"').rstrip('/')
                    if entry and not MILESTONE.search(entry):
                        entries.add(entry)
    return entries


def control_input_files():
    out = []
    for root, dirs, files in os.walk(A + '/controls'):
        dirs.sort()
        if root == A + '/controls':
            continue
        for f in sorted(files):
            out.append(os.path.join(root, f))
    return out


def listing(paths, base, header):
    lines = [header]
    for p in sorted(paths):
        lines.append('%s  %d  %s' % (sha256(p), os.path.getsize(p), os.path.relpath(p, base)))
    return '\n'.join(lines) + '\n'


def check(m, final):
    problems = []
    dests = [d for d, _ in m]
    if len(set(dests)) != len(dests):
        problems.append('duplicate destination')
    for d, s in m:
        parts = d.split('/')
        if not all(NAME.match(p) for p in parts):
            problems.append('name: ' + d)
        if d.endswith(BAD_SUFFIX):
            problems.append('suffix: ' + d)
        if s in GENERATED and not final:
            continue
        if not os.path.exists(s) or not regular(s):
            problems.append('source not a regular file: ' + s)
    staged = {s for _, s in m}
    top = [A + '/' + n for n in sorted(os.listdir(A)) if regular(A + '/' + n)]
    unclassified = [p for p in top if p not in staged and p not in LEFT_OUT_TOP and p != MAP]
    entries = untracked_entries()
    hits = []
    for d, s in m:
        if s in GENERATED and not final:
            continue
        text = open(s, 'rb').read().decode('utf-8', errors='replace')
        n = sum(1 for e in entries if e in text)
        if n:
            hits.append((d, n))
    empty = [d for d, s in m if (final or s not in GENERATED) and os.path.getsize(s) == 0]
    return problems, unclassified, len(entries), hits, empty


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in ('plan', 'write'):
        print('usage: make_stage_1.py plan | write', file=sys.stderr)
        return 2
    write = sys.argv[1] == 'write'
    m = build()
    if write:
        for p in (STAGE, MAP, DEV_DIGESTS, CONTROL_DIGESTS):
            if os.path.exists(p):
                print('refusing: exists: ' + p, file=sys.stderr)
                return 1
        dev = [A + '/dev_evidence_1/' + n for n in sorted(os.listdir(A + '/dev_evidence_1'))]
        with open(DEV_DIGESTS, 'x', encoding='utf-8') as h:
            h.write(listing(dev, A, 'sha256  size  path (relative to the subagent scratch folder) - the five files of '
                                    'dev_evidence_1, the development run of the new driver (12:56:24-12:56:38 UTC); '
                                    'the run of record holds the same bytes'))
        inputs = control_input_files()
        with open(CONTROL_DIGESTS, 'x', encoding='utf-8') as h:
            h.write(listing(inputs, A, 'sha256  size  path (relative to the subagent scratch folder) - every control '
                                       'input under controls/<control>/, in place of the copies themselves'))
    problems, unclassified, n_entries, hits, empty = check(m, write)
    print('files to stage: %d (%d bytes so far known)' % (len(m), sum(os.path.getsize(s) for _, s in m
                                                                       if os.path.exists(s))))
    print('folders: %s' % ', '.join(sorted({os.path.dirname(d) for d, _ in m})))
    print('problems: %s' % ('none' if not problems else '; '.join(problems)))
    print('top-level scratch files neither staged nor named as left out: %s'
          % ('none' if not unclassified else ', '.join(os.path.basename(p) for p in unclassified)))
    print('privacy: %d untracked entries of the author read; staged files containing one: %s'
          % (n_entries, 'none' if not hits else '; '.join('%s (%d)' % h for h in hits)))
    print('empty files among them: %s' % ('none' if not empty else ', '.join(empty)))
    if problems or unclassified or hits:
        print('NOT WRITTEN' if write else 'plan has problems')
        return 1
    if not write:
        return 0
    rows = []
    for d, s in sorted(m):
        target = PLACE + '/' + d
        os.makedirs(os.path.dirname(target), exist_ok=True)
        data = open(s, 'rb').read()
        with open(target, 'xb') as h:
            h.write(data)
        os.chmod(target, 0o644)
        digest = hashlib.sha256(data).hexdigest()
        assert sha256(target) == digest and os.path.getsize(target) == len(data)
        rows.append((digest, len(data), d, s))
    with open(MAP, 'x', encoding='utf-8') as h:
        h.write(''.join('%s\t%s\n' % (d, s) for _, _, d, s in rows))
    with open(STAGE + '/MANIFEST.txt', 'x', encoding='utf-8') as h:
        h.write(''.join('%s  %d  %s  %s\n' % r for r in rows))
    n_inputs = len(control_input_files())
    n_input_dirs = len([n for n in os.listdir(A + '/controls') if os.path.isdir(A + '/controls/' + n)])
    final_files = sorted(os.listdir(A + '/final'))
    left = [
        'Left out of the staging tree stage_1/place, and why (Phase 4b, Task B; nothing is placed by the subagent).',
        '',
        '- ' + A + '/private/ (%d files): the outputs of git status of every phase; they hold names of untracked '
        'files of the author and are never staged.' % len(os.listdir(A + '/private')),
        '- ' + A + '/final/ (%d files) and the scripts assemble_main_text_v1.py, quote_check_main_text_v1.py and '
        'count_main_text_v1.py: the report\'s templates, dry runs, text versions and their checks, which are added '
        'in the placement phase.' % len(final_files),
        '- ' + A + '/dev_evidence_1/ (5 files): replaced by subagent/driver_development/dev_evidence_1_digests.txt; '
        'the run of record holds the same bytes (subagent/runs_of_record/record_table_lrs.txt).',
        '- ' + A + '/controls/<control>/ (%d files in %d folders): the control inputs, replaced by '
        'subagent/controls/control_inputs_digests.txt.' % (n_inputs, n_input_dirs),
        '- The two Task 0 files that the Phase 4 brief named: never written (the session withdrew them in its '
        'Phase 4b brief); their content was returned as text in the Phase 4 hand-back.',
        '- ' + MAP + ', ' + STAGE + '/MANIFEST.txt and this file: the lists of the staging tree, kept beside it.',
        '',
        'Notes:',
        '- Staged although empty, as evidence that an output was empty: %s.'
        % (', '.join(empty) if empty else 'none'),
        '- Renamed by appending .txt: conform_template.lean, conform.lean, inventory.lean (subagent/phase1/).',
        '- The fourteen outputs of run 1 already lie in the evidence folder (written there by the verifier); they '
        'are not part of this tree.',
    ]
    with open(STAGE + '/left_out.txt', 'x', encoding='utf-8') as h:
        h.write('\n'.join(left) + '\n')
    total = sum(r[1] for r in rows)
    print('written: %d files, %d bytes, under %s; map %s; manifest and left_out in %s' % (len(rows), total, PLACE,
                                                                                         MAP, STAGE))
    print('MANIFEST.txt sha256 %s; stage_map_1.tsv sha256 %s; left_out.txt sha256 %s'
          % (sha256(STAGE + '/MANIFEST.txt'), sha256(MAP), sha256(STAGE + '/left_out.txt')))
    return 0


if __name__ == '__main__':
    sys.exit(main())
