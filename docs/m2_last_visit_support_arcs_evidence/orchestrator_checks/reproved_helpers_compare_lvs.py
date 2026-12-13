#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): compare, line by line, the two private helpers that
SupportArcs.lean proves again with their originals in PlateauFirstContactVisitCount/ShortestGap.lean. A helper is
taken from its `private theorem <name>` line to the line before the next blank line. Reads two files of the
worktree; writes nothing.
usage: python3 -I reproved_helpers_compare_lvs.py"""
import hashlib, time
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/'
NEW = 'TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean'
OLD = 'TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean'
print('time %s GMT' % time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime()))
def block(path, name):
    L = open(WT + path, encoding='utf-8').read().split('\n')
    starts = [i for i, l in enumerate(L) if l.startswith('private theorem ' + name + ' ')]
    assert len(starts) == 1, (path, name, starts)
    i = starts[0]; j = i
    while j < len(L) and L[j].strip(): j += 1
    return i + 1, j, L[i:j]
for p in (NEW, OLD):
    b = open(WT + p, 'rb').read(); print('%s: %d lines, sha256 %s' % (p, b.count(b'\n'), hashlib.sha256(b).hexdigest()))
for name in ('history_label_succ', 'onGamma_succ_xor_succ_succ'):
    a1, a2, A = block(NEW, name); b1, b2, B = block(OLD, name)
    diff = [(k, x, y) for k, (x, y) in enumerate(zip(A, B)) if x != y]
    print('%s: SupportArcs.lean lines %d to %d (%d lines) | ShortestGap.lean lines %d to %d (%d lines) | identical line by line: %s' % (
        name, a1, a2, len(A), b1, b2, len(B), A == B))
    for k, x, y in diff[:6]:
        print('   differs at line %d of the block:\n      new: %s\n      old: %s' % (k + 1, x[:150], y[:150]))
    print('   the line before the block in SupportArcs.lean: %s' % open(WT + NEW, encoding='utf-8').read().split('\n')[a1 - 2][:160])
