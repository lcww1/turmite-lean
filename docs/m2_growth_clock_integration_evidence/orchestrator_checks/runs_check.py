#!/usr/bin/env python3
"""Orchestrator: for each REDUCED module, show how the destination is cut from its source: the maximal runs of
destination lines that are contiguous source lines (source range <-> destination range), the source line just before
and just after each run, and every destination line that belongs to no run. Reads the fetched sources and the three
named destination files only. Usage: python3 -I runs_check.py"""
import difflib
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
M = SP + '/gci_sources/m5/research/'
PAIRS = [('FourLeftFourRight.lean', 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/FourLeftFourRight.lean'),
         ('TourStarts.lean', 'LLRR-doubling-parallel-20261120/footprint/TourStarts.lean'),
         ('Clock.lean', 'LLRR-growth-strategies-20261121/clock/Clock.lean')]
for name, src in PAIRS:
    a = open(M + src, encoding='utf-8').read().split('\n')
    b = open(REPO + '/TurmiteLean/Highways/' + name, encoding='utf-8').read().split('\n')
    sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    print('=' * 110)
    print('%s  (source %d lines, destination %d lines)' % (name, len(a) - 1, len(b) - 1))
    covered = set()
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag != 'equal':
            continue
        covered.update(range(j1, j2))
        print('  run: source %3d-%3d  <->  destination %3d-%3d  (%d lines)' % (i1 + 1, i2, j1 + 1, j2, i2 - i1))
        print('        before (source %3d): %s' % (i1, a[i1 - 1][:110] if i1 > 0 else '<start of file>'))
        print('        first             : %s' % a[i1][:110])
        print('        last              : %s' % a[i2 - 1][:110])
        print('        after  (source %3d): %s' % (i2 + 1, a[i2][:110] if i2 < len(a) else '<end of file>'))
    rest = [j for j in range(len(b)) if j not in covered]
    print('  destination lines in no run: %d' % len(rest))
    for j in rest:
        print('     dest %3d: %s' % (j + 1, b[j][:150]))
    # blank-only runs note
