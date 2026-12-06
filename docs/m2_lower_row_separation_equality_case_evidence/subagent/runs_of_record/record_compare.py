"""Compare the outputs of a run of record with the earlier run's files and with the baseline blobs (Phase 3).

Usage: python3 -I record_compare.py parity|f2f3|trc|lrs. The only process it starts is git, read-only, as
`git -C /Users/liamwelsh/Claude/turmite-lean cat-file blob <BASE>:<path>` for each named reference file (the Phase 3
brief allows a small script that starts only that git process); it lists only the run's own destination and reads, of
the earlier evidence folder, only the files that the brief names. It writes its table to record_table_<run>.txt under A
(refusing to overwrite) and, for the verifier, the line-by-line comparison of the two run outputs to
record_parity_output_compare.txt.
"""

import difflib
import hashlib
import os
import stat
import subprocess
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs_record'
BASE = '487ffcd11f38bab625d25d65bd7c666d5d6701fd'
PAR = 'docs/m2_top_right_cell_first_contact_evidence'

FOURTEEN = (['toolchain.txt', 'kernel_axiom_audit.txt', 'theorem_statements.txt']
            + [p + s for p in ('highways_', 'plateau_', 'plateau_separation_', 'plateau_first_contact_',
                               'plateau_terminal_sliding_')
               for s in ('kernel_axiom_audit.txt', 'theorem_statements.txt')]
            + ['plateau_terminal_sliding_kernel_identities.txt'])
ENDINGS = ('kernel_axiom_audit.txt', 'kernel_declarations.txt', 'kernel_identities.txt', 'theorem_statements.txt')

RUNS = {
    'parity': (REPO + '/docs/m2_lower_row_separation_equality_case_evidence', PAR, FOURTEEN),
    'f2f3': (REC + '/focused_f2_f3', PAR + '/focused_f2_f3',
             ['toolchain.txt'] + ['plateau_slide_failure_' + e for e in ENDINGS]),
    'trc': (REC + '/focused_top_right_cell', PAR + '/focused',
            ['toolchain.txt'] + ['plateau_top_right_cell_' + e for e in ENDINGS]),
    'lrs': (REC + '/focused_lower_row_separation', None,
            ['toolchain.txt'] + ['plateau_lower_row_separation_' + e for e in ENDINGS]),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in RUNS:
        print('usage: record_compare.py parity|f2f3|trc|lrs', file=sys.stderr)
        return 2
    run = sys.argv[1]
    dest, ref_rel, names = RUNS[run]
    out = ['run %s: destination %s' % (run, dest)]
    listed = sorted(os.listdir(dest))
    out.append('destination listing (name, bytes, mode):')
    for name in listed:
        st = os.lstat(dest + '/' + name)
        out.append('  %s %d %s' % (name, st.st_size, stat.filemode(st.st_mode)))
    extra = sorted(set(listed) - set(names))
    missing = sorted(set(names) - set(listed))
    out.append('expected names: %d; present: %d; missing: %s; unexpected: %s'
               % (len(names), len(listed), missing or 'none', extra or 'none'))
    if run == 'lrs':
        out.append('name\tbytes\tsha256\tidentical to the development run file (dev_evidence_1)')
    else:
        out.append('name\tbytes\tsha256\tidentical to the working-tree file\tidentical to the baseline blob')
    all_same = not missing and not extra
    for name in names:
        try:
            data = open(dest + '/' + name, 'rb').read()
        except OSError as error:
            out.append('%s\t(missing: %s)' % (name, error))
            all_same = False
            continue
        if run == 'lrs':
            other = open(A + '/dev_evidence_1/' + name, 'rb').read()
            same = data == other
            all_same = all_same and same
            out.append('%s\t%d\t%s\t%s' % (name, len(data), sha(data), 'yes' if same else 'NO'))
            continue
        worktree = open(REPO + '/' + ref_rel + '/' + name, 'rb').read()
        blob = subprocess.run(['git', '-C', REPO, 'cat-file', 'blob', BASE + ':' + ref_rel + '/' + name],
                              capture_output=True)
        if blob.returncode != 0:
            out.append('%s\t%d\t%s\t%s\tgit cat-file failed: %s' % (name, len(data), sha(data),
                                                                    'yes' if data == worktree else 'NO',
                                                                    blob.stderr.decode('utf-8', 'replace').strip()))
            all_same = False
            continue
        same_wt = data == worktree
        same_blob = sha(data) == sha(blob.stdout)
        all_same = all_same and same_wt and same_blob
        out.append('%s\t%d\t%s\t%s\t%s' % (name, len(data), sha(data), 'yes' if same_wt else 'NO',
                                           'yes' if same_blob else 'NO (blob ' + sha(blob.stdout) + ')'))
    out.append('RESULT: ' + ('every expected file present, nothing else, all identical' if all_same
                             else 'NOT all identical or not exactly the expected names'))
    with open(A + '/record_table_' + run + '.txt', 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(out) + '\n')
    print('\n'.join(out))
    if run == 'parity':
        ours = open(A + '/record_parity_run.txt', encoding='utf-8').read().splitlines()
        theirs = open(REPO + '/' + PAR + '/verify_parity_output.txt', encoding='utf-8').read().splitlines()
        lines = ['line-by-line comparison of %s/record_parity_run.txt (%d lines) with %s/verify_parity_output.txt (%d lines)'
                 % (A, len(ours), PAR, len(theirs))]
        differing = [(k + 1, a, b) for k, (a, b) in enumerate(zip(ours, theirs)) if a != b]
        for k, a, b in differing:
            lines.append('line %d differs:\n  this run:    %s\n  earlier run: %s' % (k, a, b))
        if len(ours) != len(theirs):
            lines.append('the line counts differ; unified diff follows')
            lines.extend(difflib.unified_diff(theirs, ours, 'earlier run', 'this run', lineterm=''))
        lines.append('differing lines at the same positions: %d' % len(differing))
        with open(A + '/record_parity_output_compare.txt', 'x', encoding='utf-8') as handle:
            handle.write('\n'.join(lines) + '\n')
        print('\n'.join(lines))
    return 0 if all_same else 1


if __name__ == '__main__':
    sys.exit(main())
