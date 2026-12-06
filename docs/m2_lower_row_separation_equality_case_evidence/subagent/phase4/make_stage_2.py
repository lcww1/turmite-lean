"""Prepare the second staging tree (Phase 5, Task C) in scratch; nothing is placed (python3 -I; starts no process).

Usage: python3 -I make_stage_2.py plan
       python3 -I make_stage_2.py write "<clock reading taken by date -u in the same command>"
Rules as for make_stage_1.py (names [A-Za-z0-9_.-], no .lean/.olean/.ilean/.ndjson ending, no link, mode 644,
nothing from private/, every copy's digest checked against its source, no staged file holding an untracked entry of
the author, which is read from the scratch status files and never printed). Changes against stage_1, as the Phase 5
brief asks:
  (a) the three full listings of the shasum -c runs over the tracked list are not placed; three summaries written
      by this script (new files in the scratch folder) stand at their places, with the command, the clock readings,
      the counts made from the listings now, and each listing's sha256 and size;
  (b) subagent/report/ holds how the report was built (the assembler, the one template of the second version, the
      quotation check and the counting script with their outputs on the second version, the claims script and
      claims_v2.txt, the diff from the first version, and main_text_v1_r1.md); the second version's text, the first
      assembly, the dry runs and the superseded templates are listed in left_out.txt;
  (c) subagent/phase4/ keeps make_stage_1.py and gains this script; the output files of both staging commands are
      classified in left_out.txt; every file of the scratch folder's top level and of final/ is either staged or
      classified, else nothing is written;
  (d) the four logs are copied last: each gets, in scratch, one closing line with the clock reading given on the
      command line, and is then copied; the map, the manifest and left_out.txt are written after that.
"""

import fnmatch
import hashlib
import os
import re
import stat
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs_record'
BASELINE = '/private/tmp/claude-501/s/287161708042/scratchpad/baseline_lrs/tracked.sha256'
EV = 'docs/m2_lower_row_separation_equality_case_evidence'
S = EV + '/subagent/'
STAGE = A + '/stage_2'
PLACE = STAGE + '/place'
MAP = A + '/stage_map_2.tsv'
NAME = re.compile(r'^[A-Za-z0-9_.-]+$')
BAD_SUFFIX = ('.lean', '.olean', '.ilean', '.ndjson')
MILESTONE = re.compile(r'TurmiteLean/|scripts/|m2_lower_row')
LOGS = ['clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt']
SUMMARIES = [  # (full listing, summary, folder, phase, clock labels: start, end or None)
    ('shasum_tracked_check.txt', 'shasum_tracked_check_summary.txt', 'phase1', 'Phase 1, step 6',
     'step 6 shasum check start:', 'step 6 shasum check end:'),
    ('shasum_tracked_check_p2.txt', 'shasum_tracked_check_p2_summary.txt', 'driver_development', 'Phase 2, step 5',
     'phase 2 step 5 tracked hash check and listings:', None),
    ('shasum_tracked_check_p3.txt', 'shasum_tracked_check_p3_summary.txt', 'runs_of_record', 'Phase 3, step 11',
     'phase 3 step 11 state check:', None),
]
GROUPS = [  # as in stage_1, without the logs (copied last) and without the three full listings
    ('phase1', ['build_TopRightCell.txt', 'build_repository.txt', 'dev_compile_1.txt', 'lean_TopRightCell.txt',
                'conform_template.lean', 'conform_template_out_1.txt', 'gen_conform.py', 'conform.lean',
                'conform_out.txt', 'inventory.lean', 'inventory_out.txt', 'scan_module.py', 'scan.txt',
                'shasum_tracked_check_summary.txt']),
    ('phase1b_paper', ['paper_v1.md', 'paper_v1_template.md', 'paper_v1_template_b.md', 'paper_v1_draft1.md',
                       'paper_v1_draft2.md', 'paper_v1_draft3.md', 'paper_v1_draft4.md', 'assemble_paper_v1.py',
                       'quote_check_paper_v1.py', 'quote_check_paper_v1_out.txt']),
    ('driver_development', ['make_driver.py', 'driver_replacements.txt', 'driver_diff.txt', 'driver_diff_2.txt',
                            'expected_theorem_statements.txt', 'expected_theorem_statements_stderr.txt',
                            'dev_run_1.txt', 'dev_evidence_1_digests.txt', 'shasum_tracked_check_p2_summary.txt']),
    ('controls', ['make_controls.py', 'controls_results.py', 'control_inputs_digests.txt']),
    ('runs_of_record', ['record_compare.py', 'record_table_parity.txt', 'record_table_f2f3.txt',
                        'record_table_trc.txt', 'record_table_lrs.txt', 'record_parity_output_compare.txt',
                        'p3_freshness.txt', 'handback3_notes.md', 'shasum_tracked_check_p3_summary.txt']),
    ('phase4', ['make_stage_1.py', 'make_stage_2.py', 'state_check_p4b_digests.txt']),
    ('phase5', ['name_check_p5.py', 'name_check_p5_out.txt', 'state_check_p5_digests.txt']),
    ('report', ['assemble_main_text_v1.py', 'quote_check_main_text_v1.py', 'count_main_text_v2.py',
                'claims_v2.py']),
]
REPORT_FINAL = ['main_text_v2_template.md', 'quote_check_main_text_v2_out.txt', 'counts_main_text_v2.txt',
                'claims_v2.txt', 'diff_v1_r1_to_v2.txt', 'main_text_v1_r1.md']
LEFT_TOP = {
    'shasum_tracked_check.txt': '(a) full listing of the Phase 1 shasum -c run; shasum_tracked_check_summary.txt stands '
                                'at its place (subagent/phase1/)',
    'shasum_tracked_check_p2.txt': '(a) full listing of the Phase 2 shasum -c run; shasum_tracked_check_p2_summary.txt '
                                   'stands at its place (subagent/driver_development/)',
    'shasum_tracked_check_p3.txt': '(a) full listing of the Phase 3 shasum -c run; shasum_tracked_check_p3_summary.txt '
                                   'stands at its place (subagent/runs_of_record/)',
    'count_main_text_v1.py': 'the counting script of the first version, superseded by count_main_text_v2.py, whose '
                             'head says what changed',
    'claims_v1.py': 'the claims script of the first version, superseded by claims_v2.py',
    'stage_map_1.tsv': 'output of make_stage_1.py write: the map of the first staging tree, superseded by this tree',
    'stage_map_2.tsv': 'output of make_stage_2.py write: the map of this tree, kept beside it',
}
LEFT_DIRS = {
    'private': 'the outputs of git status of every phase; they hold names of untracked files of the author and are '
               'never staged',
    'dev_evidence_1': 'the five files of the development run, replaced by '
                      'subagent/driver_development/dev_evidence_1_digests.txt (the run of record holds the same bytes, '
                      'subagent/runs_of_record/record_table_lrs.txt)',
    'controls': 'the control inputs under controls/<control>/, replaced by subagent/controls/control_inputs_digests.txt '
                '(the top-level files of controls/ are staged)',
    'stage_1': 'output of make_stage_1.py write: the first staging tree with its MANIFEST.txt and left_out.txt, '
               'superseded by this tree',
    'stage_2': 'this tree: place/ with MANIFEST.txt and this file beside it',
    'final': 'see the list of final/ below',
}
LEFT_FINAL = [
    ('main_text_v2.md', 'the second version of the report: the session places the report from the subagent\'s final '
                        'version'),
    ('main_text_v1.md', 'the first assembly of the first version, with one line of 121 characters (conduct N7)'),
    ('main_text_v1_template.md', 'superseded template (dry run 1 of the first version)'),
    ('main_text_v1_template_b.md', 'superseded template (the first version, main_text_v1_r1.md)'),
    ('main_text_v1_dry*.md', 'dry run of the first version'),
    ('main_text_v2_dry*.md', 'dry run of the second version'),
    ('assemble_*out.txt', 'console output of the assembler (the tables it prints stand in the text)'),
    ('count_dry*_out.txt', 'count of a dry run'),
    ('count_v2_dry*_out.txt', 'count of a dry run'),
    ('quote_check_dry*_out.txt', 'quotation check of a dry run'),
    ('quote_check_v2_dry*_out.txt', 'quotation check of a dry run'),
    ('quote_check_main_text_v1_out.txt', 'quotation check of the first assembly of the first version'),
    ('quote_check_main_text_v1_r1_out.txt', 'quotation check of the first version (the second version\'s is placed)'),
    ('counts_main_text_v1.txt', 'counts of the first assembly of the first version'),
    ('counts_main_text_v1_r1.txt', 'counts of the first version (the second version\'s are placed)'),
    ('claims_v1*.txt', 'claims list of the first version or a dry run of it (claims_v2.txt is placed)'),
    ('claims_v2_dry*.txt', 'dry run of the claims list of the second version'),
]


def sha256(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def regular(path):
    st = os.lstat(path)
    return stat.S_ISREG(st.st_mode) and not stat.S_ISLNK(st.st_mode)


def dest_name(name):
    return name + '.txt' if name.endswith(BAD_SUFFIX) else name


def clock_value(label):
    for line in open(A + '/clock.txt', encoding='utf-8'):
        if line.startswith(label):
            return line[len(label):].strip()
    raise SystemExit('clock label not found: ' + label)


def summary_text(listing, phase, start_label, end_label):
    path = A + '/' + listing
    lines = open(path, encoding='utf-8', errors='replace').read().split('\n')
    if lines and lines[-1] == '':
        lines = lines[:-1]
    ok = sum(1 for x in lines if x.endswith(': OK'))
    end = clock_value(end_label) if end_label else 'not logged (the clock holds only the reading taken at the start ' \
                                                   'of the command)'
    return '\n'.join([
        'Summary of the full listing %s/%s, the output of the subagent\'s shasum -c run of %s over the tracked list '
        'of the baseline; the listing itself is not placed.' % (A, listing, phase),
        'command: shasum -a 256 -c %s, run from the repository root with its output redirected into the listing (the '
        'form that the Phase 1 brief gives; the subagent\'s logs do not hold the command line itself, the session\'s '
        'record of its tool calls does)' % BASELINE,
        'start (clock.txt, "%s"): %s' % (start_label.rstrip(':'), clock_value(start_label)),
        'end (clock.txt): %s' % end,
        'lines: %d' % len(lines),
        'lines ending in ": OK": %d' % ok,
        'other lines: %d' % (len(lines) - ok),
        'full listing: %d bytes, sha256 %s' % (os.path.getsize(path), sha256(path)),
        'counted by %s/make_stage_2.py from the listing as it is now' % A,
    ]) + '\n'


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
            m.append((S + folder + '/' + dest_name(name), A + '/' + name))
    for name in REPORT_FINAL:
        m.append((S + 'report/' + dest_name(name), A + '/final/' + name))
    for name in sorted(os.listdir(A + '/controls')):
        if regular(A + '/controls/' + name):
            m.append((S + 'controls/' + dest_name(name), A + '/controls/' + name))
    logs = [(S + 'logs/' + name, A + '/' + name) for name in LOGS]
    return m, logs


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


def classify(staged_sources):
    unclassified, left = [], []
    for name in sorted(os.listdir(A)):
        path = A + '/' + name
        if os.path.isdir(path) and not os.path.islink(path):
            if name in LEFT_DIRS:
                left.append((path + '/', LEFT_DIRS[name]))
            else:
                unclassified.append(path + '/')
        elif path in staged_sources:
            continue
        elif name in LEFT_TOP:
            left.append((path, LEFT_TOP[name]))
        else:
            unclassified.append(path)
    for name in sorted(os.listdir(A + '/final')):
        path = A + '/final/' + name
        if path in staged_sources:
            continue
        reason = next((r for pattern, r in LEFT_FINAL if fnmatch.fnmatch(name, pattern)), None)
        if reason:
            left.append((path, reason))
        else:
            unclassified.append(path)
    return unclassified, left


def check(pairs, final):
    problems = []
    dests = [d for d, _ in pairs]
    if len(set(dests)) != len(dests):
        problems.append('duplicate destination')
    for d, s in pairs:
        if not all(NAME.match(p) for p in d.split('/')):
            problems.append('name: ' + d)
        if d.endswith(BAD_SUFFIX):
            problems.append('suffix: ' + d)
        if not final and s.endswith('_summary.txt'):
            continue
        if not os.path.exists(s) or not regular(s):
            problems.append('source not a regular file: ' + s)
        if s.startswith(A + '/private/'):  # the scratch folder's private/, not the /private of /private/tmp
            problems.append('from private/: ' + s)
    return problems


def privacy(pairs, final):
    entries = untracked_entries()
    hits = []
    for d, s in pairs:
        if not final and s.endswith('_summary.txt'):
            continue
        text = open(s, 'rb').read().decode('utf-8', errors='replace')
        n = sum(1 for e in entries if e in text)
        if n:
            hits.append((d, n))
    return len(entries), hits


def copy(d, s):
    target = PLACE + '/' + d
    os.makedirs(os.path.dirname(target), exist_ok=True)
    data = open(s, 'rb').read()
    with open(target, 'xb') as h:
        h.write(data)
    os.chmod(target, 0o644)
    digest = hashlib.sha256(data).hexdigest()
    assert sha256(target) == digest and os.path.getsize(target) == len(data) and digest == sha256(s)
    return digest, len(data), d, s


def main():
    if len(sys.argv) < 2 or sys.argv[1] not in ('plan', 'write') or (sys.argv[1] == 'write' and len(sys.argv) != 3):
        print('usage: make_stage_2.py plan | write "<clock reading>"', file=sys.stderr)
        return 2
    write = sys.argv[1] == 'write'
    m, logs = build()
    staged_sources = {s for _, s in m + logs}
    for listing, summary, folder, phase, start, end in SUMMARIES:
        staged_sources.add(A + '/' + summary)
    if write:
        for p in [STAGE, MAP] + [A + '/' + x[1] for x in SUMMARIES]:
            if os.path.exists(p):
                print('refusing: exists: ' + p, file=sys.stderr)
                return 1
        for listing, summary, folder, phase, start, end in SUMMARIES:
            with open(A + '/' + summary, 'x', encoding='utf-8') as h:
                h.write(summary_text(listing, phase, start, end))
    problems = check(m + logs, write)
    unclassified, left = classify(staged_sources)
    n_entries, hits = privacy(m + logs, write)
    print('files to stage: %d, the four logs last among them' % (len(m) + len(logs)))
    print('problems: %s' % ('none' if not problems else '; '.join(problems)))
    print('unclassified: %s' % ('none' if not unclassified else ', '.join(unclassified)))
    print('privacy: %d untracked entries read; staged files containing one: %s'
          % (n_entries, 'none' if not hits else '; '.join('%s (%d)' % h for h in hits)))
    if problems or unclassified or hits:
        print('NOT WRITTEN' if write else 'plan has problems')
        return 1
    if not write:
        return 0
    rows = [copy(d, s) for d, s in sorted(m)]
    closing = ('=== The placed copy of this log ends with this line. Clock reading: %s (date -u, taken by the staging '
               'command). Later entries stay in the scratch log. ===\n' % sys.argv[2])
    for d, s in logs:
        with open(s, 'a', encoding='utf-8') as h:
            h.write(closing)
    n_entries, hits = privacy(logs, True)
    if hits:
        print('NOT WRITTEN: a log holds an untracked entry', file=sys.stderr)
        return 1
    rows += [copy(d, s) for d, s in logs]
    rows.sort(key=lambda r: r[2])
    with open(MAP, 'x', encoding='utf-8') as h:
        h.write(''.join('%s\t%s\n' % (d, s) for _, _, d, s in rows))
    with open(STAGE + '/MANIFEST.txt', 'x', encoding='utf-8') as h:
        h.write(''.join('%s  %d  %s  %s\n' % r for r in rows))
    empty = [d for _, size, d, _ in rows if size == 0]
    out = ['Left out of the staging tree stage_2/place, and why (Phase 5, Task C; nothing is placed by the subagent).',
           'Every file of the scratch folder\'s top level and of final/ is either staged (MANIFEST.txt) or listed here.',
           '']
    out += ['- %s: %s' % (p, r) for p, r in left]
    out += ['- The two Task 0 files that the Phase 4 brief named: never written (the session withdrew them in its Phase '
            '4b brief); their content was returned as text in the Phase 4 hand-back.',
            '',
            'Notes:',
            '- Staged although empty, as evidence that an output was empty: %s.' % (', '.join(empty) or 'none'),
            '- Renamed by appending .txt: conform_template.lean, conform.lean, inventory.lean (subagent/phase1/).',
            '- The four logs were copied last, each closed by the line "%s".' % closing.strip(),
            '- The fourteen outputs of run 1 already lie in the evidence folder (written there by the verifier); they '
            'are not part of this tree.']
    with open(STAGE + '/left_out.txt', 'x', encoding='utf-8') as h:
        h.write('\n'.join(out) + '\n')
    total = sum(r[1] for r in rows)
    folders = sorted({os.path.dirname(r[2])[len(EV) + 1:] or '.' for r in rows})
    print('written: %d files, %d bytes; folders: %s' % (len(rows), total, ', '.join(folders)))
    print('stage_map_2.tsv sha256 %s; MANIFEST.txt sha256 %s; left_out.txt sha256 %s'
          % (sha256(MAP), sha256(STAGE + '/MANIFEST.txt'), sha256(STAGE + '/left_out.txt')))
    print('empty files: %d; left-out entries: %d' % (len(empty), len(left)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
