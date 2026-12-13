#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): check that each of the commission's 49 standard output
paths, and verify_parity_output.txt, is a blob in the tree of the baseline commit, and that the worktree's file at
each path has that blob's bytes. Starts read-only git processes (`ls-tree` on the named paths only; no listing of
the archive). Writes nothing.
usage: python3 -I baseline_paths_check_lvs.py"""
import hashlib, subprocess, time
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
BASE = 'a3d09ee7552b9c49e2bb9e47fb9b5db48547c471'
PAR = 'docs/m2_north_edge_history_shortest_gap_evidence/'
fourteen = ['toolchain.txt'] + [p + s for p in ('', 'highways_', 'plateau_', 'plateau_separation_', 'plateau_first_contact_', 'plateau_terminal_sliding_')
                                for s in ('kernel_axiom_audit.txt', 'theorem_statements.txt')] + ['plateau_terminal_sliding_kernel_identities.txt']
assert len(fourteen) == 14
FOLD = (('focused_f2_f3', 'plateau_slide_failure'), ('focused_top_right_cell', 'plateau_top_right_cell'),
        ('focused_lower_row_separation', 'plateau_lower_row_separation'), ('focused_south_support_side', 'plateau_south_support_side'),
        ('focused_first_contact_visit_count', 'plateau_first_contact_visit_count'), ('focused_all_gap_sharing', 'plateau_all_gap_sharing'),
        ('focused', 'plateau_north_edge_history'))
paths = [PAR + n for n in fourteen]
for d, tag in FOLD:
    paths += [PAR + d + '/toolchain.txt'] + [PAR + d + '/' + tag + '_' + e for e in ('kernel_axiom_audit.txt', 'kernel_declarations.txt', 'kernel_identities.txt', 'theorem_statements.txt')]
assert len(paths) == 49 and len(set(paths)) == 49
extra = PAR + 'verify_parity_output.txt'
print('time %s GMT | baseline %s' % (time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime()), BASE))
blob = same = 0
for p in paths + [extra]:
    out = subprocess.run(['git', '--no-optional-locks', '-C', WT, 'ls-tree', BASE, '--', p], capture_output=True, text=True, check=True).stdout.strip()
    if out and out.split()[1] == 'blob' and out.split('\t')[1] == p:
        blob += 1
        d = open(WT + '/' + p, 'rb').read()
        same += hashlib.sha1(b'blob %d\0' % len(d) + d).hexdigest() == out.split()[2]
    else:
        print('   NOT A BLOB at the baseline:', p)
print('standard output paths: %d (14 in the archive root, 7 folders of 5) + verify_parity_output.txt' % len(paths))
print('blobs in the tree of the baseline: %d of %d | worktree file with the blob\'s bytes: %d of %d' % (blob, len(paths) + 1, same, len(paths) + 1))
