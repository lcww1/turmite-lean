#!/usr/bin/env python3
"""Orchestrator (growth-clock integration): compare each new module under TurmiteLean/Highways with its M5 source.
For every destination file it prints: size, lines, SHA-256; whether it is byte-identical to its source; otherwise a
line diff (difflib opcodes) classified as: lines only in the destination (inserted), lines only in the source
(omitted), replaced lines. For a REDUCED module the destination must be a subsequence of the source apart from its
header: inserted lines are listed in full so that every one can be read. It also lists, per source module, the
declarations (by a line regex) that are present / absent in the destination.
Reads only: the fetched sources (scratch) and the named destination files. Nothing is executed.
Usage: python3 -I verbatim_check_orch.py [--full-diff]"""
import difflib
import hashlib
import os
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
M = SP + '/gci_sources/m5/research'
D = REPO + '/TurmiteLean/Highways'
SRC = {
    'WordWalker.lean': 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/WordWalker.lean',
    'FourLeftFourRight.lean': 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/FourLeftFourRight.lean',
    'GrowthClock.lean': 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/GrowthClock.lean',
    'AreaClock.lean': 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/AreaClock.lean',
    'ZeroTours.lean': 'LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/ZeroTours.lean',
    'Footprint.lean': 'LLRR-doubling-parallel-20261120/footprint/Footprint.lean',
    'TourStarts.lean': 'LLRR-doubling-parallel-20261120/footprint/TourStarts.lean',
    'Clock.lean': 'LLRR-growth-strategies-20261121/clock/Clock.lean',
    'EdgeClock.lean': 'LLRR-growth-strategies-20261121/clock/EdgeClock.lean',
}
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([\w.']+)")
full = '--full-diff' in sys.argv


def sha(b):
    return hashlib.sha256(b).hexdigest()


present = sorted(f for f in os.listdir(D) if f.endswith('.lean')) if os.path.isdir(D) else []
print('destination directory:', D, '| Lean files:', len(present), present)
other = sorted(f for f in os.listdir(D) if not f.endswith('.lean')) if os.path.isdir(D) else []
print('other entries in the directory:', other)
for name in present:
    dst = open(os.path.join(D, name), 'rb').read()
    print('=' * 100)
    print('%s: %d bytes, %d lines, sha256 %s' % (name, len(dst), dst.count(b'\n'), sha(dst)))
    if name not in SRC:
        print('   NO M5 SOURCE (new in this milestone?)')
        txt = dst.decode('utf-8')
        print('   imports:', re.findall(r'^import\s+(\S+)', txt, re.M))
        print('   declarations:', [(k, n) for k, n in DECL.findall(txt)] if False else [m.group(2) for m in map(DECL.match, txt.split('\n')) if m])
        continue
    src = open(os.path.join(M, SRC[name]), 'rb').read()
    print('   source %s: %d bytes, %d lines, sha256 %s' % (SRC[name], len(src), src.count(b'\n'), sha(src)))
    if dst == src:
        print('   BYTE-IDENTICAL to the source')
        continue
    a, b = src.decode('utf-8').split('\n'), dst.decode('utf-8').split('\n')
    sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    eq = ins = dele = rep = 0
    inserted, replaced = [], []
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag == 'equal':
            eq += i2 - i1
        elif tag == 'insert':
            ins += j2 - j1
            inserted += [(j + 1, b[j]) for j in range(j1, j2)]
        elif tag == 'delete':
            dele += i2 - i1
        else:
            rep += 1
            replaced.append((i1 + 1, a[i1:i2], j1 + 1, b[j1:j2]))
    print('   NOT identical: equal lines %d | lines only in the destination %d | lines only in the source %d | replaced blocks %d' % (eq, ins, dele, rep))
    for j, line in inserted[: (10 ** 6 if full else 40)]:
        print('      + dest line %4d: %s' % (j, line[:170]))
    for i, old, j, new in replaced[: (10 ** 6 if full else 12)]:
        print('      ~ source line %d (%d lines) -> dest line %d (%d lines)' % (i, len(old), j, len(new)))
        for x in old[:6]:
            print('          - %s' % x[:170])
        for x in new[:6]:
            print('          + %s' % x[:170])
    # declarations
    sd = [(m.group(1), m.group(2), k + 1) for k, m in enumerate(map(DECL.match, a)) if m]
    dd = {(m.group(1), m.group(2)) for m in map(DECL.match, b) if m}
    kept = [(k, n, ln) for k, n, ln in sd if (k, n) in dd]
    omitted = [(k, n, ln) for k, n, ln in sd if (k, n) not in dd]
    extra = sorted(dd - {(k, n) for k, n, _ in sd})
    print('   source declarations %d | kept %d | omitted %d | declared only in the destination: %s' % (len(sd), len(kept), len(omitted), extra))
    print('   kept   :', ', '.join(n for _, n, _ in kept))
    print('   omitted:', ', '.join(n for _, n, _ in omitted))
    # every kept declaration block: destination text between this declaration and the next must equal the source's
    def blocks(lines):
        idx = [k for k, l in enumerate(lines) if DECL.match(l)]
        out = {}
        for q, k in enumerate(idx):
            end = idx[q + 1] if q + 1 < len(idx) else len(lines)
            m = DECL.match(lines[k])
            body = lines[k:end]
            # cut trailing lines that belong to the module footer or to a following doc comment
            while body and (body[-1].strip() == '' or body[-1].startswith(('end ', '#print', '/--', '/-!', 'open ', 'namespace ', 'section', 'noncomputable section'))):
                body.pop()
            out[(m.group(1), m.group(2))] = body
        return out
    sb, db = blocks(a), blocks(b)
    diff = [n for (k, n) in db if (k, n) in sb and sb[(k, n)] != db[(k, n)]]
    print('   kept declaration blocks whose text differs from the source block: %d %s' % (len(diff), diff[:10]))
