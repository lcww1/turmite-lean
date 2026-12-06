"""Prepare the fourth staging tree (Phase 6b, Task C) in scratch; nothing is placed (python3 -I; starts no process).

Usage: python3 -I make_stage_4.py plan
       python3 -I make_stage_4.py write "<clock reading taken by date -u in the same command>"
Rules as for make_stage_3.py (names [A-Za-z0-9_.-], no .lean/.olean/.ilean/.ndjson ending, no link, mode 644,
nothing from private/, every copy's digest checked against its source, no staged file holding an untracked entry of
the author, read from the scratch status files and never printed; every file of the scratch folder's top level and
of final/ staged or classified, else nothing is written). Changes against stage_3, as the Phase 6b brief asks:
  (a) subagent/report/ holds the files that built the FOURTH version (its template, the outputs of the quotation
      check and of the counting script on it, the claims script and claims_v4.txt); the two earlier diffs,
      main_text_v1_r1.md, main_text_v2.md and the three files of the comparison of sections 5 and 6 stay;
      diff_v3_to_v4.txt and main_text_v3.md are added; the fourth version's text is not staged; what it supersedes is
      listed in left_out.txt;
  (b) subagent/phase6b/ holds this script, the digests of this phase's state check, the outputs of the two diff
      commands of Task B, and the name check with its output;
  (c) left_out.txt names the three lists of this tree and the earlier trees stage_1/, stage_2/ and stage_3/ with
      their maps as superseded;
  (d) the four logs are copied last, each closed in scratch by one line with the clock reading given on the command
      line.
"""

import fnmatch
import hashlib
import os
import re
import stat
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs_record'
EV = 'docs/m2_lower_row_separation_equality_case_evidence'
S = EV + '/subagent/'
STAGE = A + '/stage_4'
PLACE = STAGE + '/place'
MAP = A + '/stage_map_4.tsv'
NAME = re.compile(r'^[A-Za-z0-9_.-]+$')
BAD_SUFFIX = ('.lean', '.olean', '.ilean', '.ndjson')
MILESTONE = re.compile(r'TurmiteLean/|scripts/|m2_lower_row')
LOGS = ['clock.txt', 'steps_log.txt', 'conduct.txt', 'failures.txt']
GROUPS = [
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
    ('phase6', ['make_stage_3.py', 'name_check_p6.py', 'name_check_p6_out.txt', 'state_check_p6_digests.txt']),
    ('phase6b', ['make_stage_4.py', 'state_check_p6b_digests.txt', 'diff_evidence_README_v2_to_v3.txt',
                 'diff_commit_message_v2_to_v3.txt', 'name_check_p6b.py', 'name_check_p6b_out.txt']),
    ('report', ['assemble_main_text_v1.py', 'quote_check_main_text_v1.py', 'count_main_text_v2.py', 'claims_v4.py']),
]
REPORT_FINAL = ['main_text_v4_template.md', 'quote_check_main_text_v4_out.txt', 'counts_main_text_v4.txt',
                'claims_v4.txt', 'sections_5_6_of_v2.txt', 'sections_5_6_of_v3.txt', 'sections_5_6_diff_v2_v3.txt',
                'diff_v1_r1_to_v2.txt', 'diff_v2_to_v3.txt', 'diff_v3_to_v4.txt', 'main_text_v1_r1.md',
                'main_text_v2.md', 'main_text_v3.md']
LEFT_TOP = {
    'shasum_tracked_check.txt': 'full listing of the Phase 1 shasum -c run; shasum_tracked_check_summary.txt stands at '
                                'its place (subagent/phase1/)',
    'shasum_tracked_check_p2.txt': 'full listing of the Phase 2 shasum -c run; shasum_tracked_check_p2_summary.txt '
                                   'stands at its place (subagent/driver_development/)',
    'shasum_tracked_check_p3.txt': 'full listing of the Phase 3 shasum -c run; shasum_tracked_check_p3_summary.txt '
                                   'stands at its place (subagent/runs_of_record/)',
    'count_main_text_v1.py': 'the counting script of the first version, superseded by count_main_text_v2.py, whose '
                             'head says what changed',
    'claims_v1.py': 'the claims script of the first version, superseded',
    'claims_v2.py': 'the claims script of the second version, superseded (claims_v2.txt took the +2 of the second '
                    'version\'s 9(a) for a commission section number)',
    'claims_v3.py': 'the claims script of the third version, superseded by claims_v4.py, a copy adapted to the fourth',
    'stage_map_1.tsv': 'output of make_stage_1.py write: the map of the first staging tree, superseded',
    'stage_map_2.tsv': 'output of make_stage_2.py write: the map of the second staging tree, superseded',
    'stage_map_3.tsv': 'output of make_stage_3.py write: the map of the third staging tree, superseded',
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
               'superseded',
    'stage_2': 'output of make_stage_2.py write: the second staging tree with its MANIFEST.txt and left_out.txt, '
               'superseded',
    'stage_3': 'output of make_stage_3.py write: the third staging tree with its MANIFEST.txt and left_out.txt, '
               'superseded',
    'final': 'see the list of final/ below',
}
LEFT_FINAL = [
    ('main_text_v4.md', 'the fourth version of the report: the session places the report from it'),
    ('main_text_v1.md', 'the first assembly of the first version, with one line of 121 characters (conduct N7)'),
    ('main_text_v1_template.md', 'superseded template (dry run 1 of the first version)'),
    ('main_text_v1_template_b.md', 'superseded template (the first version, main_text_v1_r1.md)'),
    ('main_text_v2_template.md', 'superseded template (the second version, main_text_v2.md)'),
    ('main_text_v3_template.md', 'superseded template (the third version, main_text_v3.md)'),
    ('main_text_v1_dry*.md', 'dry run of the first version'),
    ('main_text_v2_dry*.md', 'dry run of the second version'),
    ('main_text_v3_dry*.md', 'dry run of the third version'),
    ('main_text_v4_dry*.md', 'dry run of the fourth version'),
    ('assemble_*out.txt', 'console output of the assembler (the tables it prints stand in the text)'),
    ('count_dry*_out.txt', 'count of a dry run'),
    ('count_v2_dry*_out.txt', 'count of a dry run'),
    ('count_v3_dry*_out.txt', 'count of a dry run'),
    ('count_v4_dry*_out.txt', 'count of a dry run'),
    ('quote_check_dry*_out.txt', 'quotation check of a dry run'),
    ('quote_check_v2_dry*_out.txt', 'quotation check of a dry run'),
    ('quote_check_v3_dry*_out.txt', 'quotation check of a dry run'),
    ('quote_check_v4_dry*_out.txt', 'quotation check of a dry run'),
    ('quote_check_main_text_v1_out.txt', 'quotation check of the first assembly of the first version'),
    ('quote_check_main_text_v1_r1_out.txt', 'quotation check of the first version'),
    ('quote_check_main_text_v2_out.txt', 'quotation check of the second version'),
    ('quote_check_main_text_v3_out.txt', 'quotation check of the third version (the fourth version\'s is placed)'),
    ('counts_main_text_v1.txt', 'counts of the first assembly of the first version'),
    ('counts_main_text_v1_r1.txt', 'counts of the first version'),
    ('counts_main_text_v2.txt', 'counts of the second version'),
    ('counts_main_text_v3.txt', 'counts of the third version (the fourth version\'s are placed)'),
    ('claims_v1*.txt', 'claims list of the first version or a dry run of it'),
    ('claims_v2_dry*.txt', 'dry run of the claims list of the second version'),
    ('claims_v2.txt', 'claims list of the second version; it took the +2 of the second version\'s 9(a) for a '
                      'commission section number'),
    ('claims_v3_dry*.txt', 'dry run of the claims list of the third version'),
    ('claims_v3.txt', 'claims list of the third version (claims_v4.txt is placed)'),
    ('claims_v4_dry*.txt', 'dry run of the claims list of the fourth version'),
]
OWN_LISTS = [MAP, STAGE + '/MANIFEST.txt', STAGE + '/left_out.txt']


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
            elif name != 'stage_4':
                unclassified.append(path + '/')
        elif path in staged_sources or path in OWN_LISTS:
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


def check(pairs):
    problems = []
    dests = [d for d, _ in pairs]
    if len(set(dests)) != len(dests):
        problems.append('duplicate destination')
    for d, s in pairs:
        if not all(NAME.match(p) for p in d.split('/')):
            problems.append('name: ' + d)
        if d.endswith(BAD_SUFFIX):
            problems.append('suffix: ' + d)
        if not os.path.exists(s) or not regular(s):
            problems.append('source not a regular file: ' + s)
        if s.startswith(A + '/private/'):
            problems.append('from private/: ' + s)
    return problems


def privacy(pairs):
    entries = untracked_entries()
    hits = []
    for d, s in pairs:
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
        print('usage: make_stage_4.py plan | write "<clock reading>"', file=sys.stderr)
        return 2
    write = sys.argv[1] == 'write'
    m, logs = build()
    staged_sources = {s for _, s in m + logs}
    if write:
        for p in [STAGE, MAP]:
            if os.path.exists(p):
                print('refusing: exists: ' + p, file=sys.stderr)
                return 1
    problems = check(m + logs)
    unclassified, left = classify(staged_sources)
    n_entries, hits = privacy(m + logs)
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
    n_entries, hits = privacy(logs)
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
    out = ['Left out of the staging tree stage_4/place, and why (Phase 6b, Task C; nothing is placed by the subagent).',
           'Every file of the scratch folder\'s top level and of final/ is either staged (MANIFEST.txt) or listed here.',
           '']
    out += ['- %s: %s' % (p, r) for p, r in left]
    out += ['- %s: the staging tree\'s own list, written after the classification' % p for p in OWN_LISTS]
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
    print('stage_map_4.tsv sha256 %s; MANIFEST.txt sha256 %s; left_out.txt sha256 %s'
          % (sha256(MAP), sha256(STAGE + '/MANIFEST.txt'), sha256(STAGE + '/left_out.txt')))
    print('empty files: %d; left-out entries: %d (and the three own lists)' % (len(empty), len(left)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
