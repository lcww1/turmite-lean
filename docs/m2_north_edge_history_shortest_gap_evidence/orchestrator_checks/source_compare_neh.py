#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): read-only source comparison.
(1) Each private theorem of ColumnHistory.lean whose name also names a private theorem of the accepted
    PlateauSouthSupportSide/SouthSide.lean: the two declarations (from the line `private theorem <name>` to the last
    non-blank line before the next declaration, docstring, `end` or `#print` line) are compared as text; their line
    ranges and byte counts are printed, and whether they are identical.
(2) The private theorem names of the two new modules, and for each whether an accepted module of the three
    directories PlateauSouthSupportSide, PlateauTopRightCell, PlateauFirstContactVisitCount and PlateauAllGapSharing
    (seven files, named from the session's library-only file list) declares a private theorem of the same name
    (explicit file list, no wildcard under TurmiteLean/).
(3) Occurrences, outside comments, of `Classical.` in the two new modules, by line.
Reads only; writes nothing; displays the compared declarations' first lines only.
usage: python3 -I source_compare_neh.py"""
import re
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
H = REPO + 'TurmiteLean/Highways/'
NEW = [H + 'PlateauNorthEdgeHistory/ColumnHistory.lean', H + 'PlateauNorthEdgeHistory/GapThreeCriterion.lean']
OLD = [H + 'PlateauSouthSupportSide/SouthSide.lean', H + 'PlateauSouthSupportSide/SharedBaseCurve.lean',
       H + 'PlateauTopRightCell/FirstContact.lean',
       H + 'PlateauFirstContactVisitCount/VisitCount.lean', H + 'PlateauFirstContactVisitCount/ShortestGap.lean',
       H + 'PlateauAllGapSharing/VisitCriterion.lean', H + 'PlateauAllGapSharing/NextLapSharing.lean']
STOP = re.compile(r'^(/--|private theorem |theorem |private lemma |lemma |private def |def |end |#print |namespace |open |section)')


def blocks(path):
    try:
        lines = open(path, encoding='utf-8').read().split('\n')
    except FileNotFoundError:
        raise SystemExit('missing file: ' + path)
    out = {}
    i = 0
    while i < len(lines):
        m = re.match(r'^private theorem ([A-Za-z0-9_\'.]+)', lines[i])
        if m:
            j = i + 1
            while j < len(lines) and not STOP.match(lines[j]):
                j += 1
            k = j
            while k > i and lines[k - 1].strip() == '':
                k -= 1
            out[m.group(1)] = (i + 1, k, '\n'.join(lines[i:k]))
            i = j
        else:
            i += 1
    return out


short = lambda p: p.replace(H, '')
src = {p: blocks(p) for p in NEW + OLD}
for p in OLD:
    print('accepted file %-55s %s' % (short(p), 'not found (left out)' if src[p] is None else '%d private theorems' % len(src[p])))
print()
for n in NEW:
    print('(1)/(2) %s: %d private theorems' % (short(n), len(src[n])))
    for name, (a, b, text) in src[n].items():
        same = [(short(o), src[o][name]) for o in OLD if src[o] is not None and name in src[o]]
        if not same:
            print('    %-48s lines %3d-%3d | no private theorem of this name in the accepted files listed' % (name, a, b))
        for o, (a2, b2, text2) in same:
            print('    %-48s lines %3d-%3d (%d bytes) | %s lines %d-%d (%d bytes) | identical text: %s' % (
                name, a, b, len(text.encode()), o, a2, b2, len(text2.encode()), text == text2))
print()
for n in NEW:
    hits = []
    incomment = False
    for i, l in enumerate(open(n, encoding='utf-8').read().split('\n'), 1):
        if '/-' in l and '-/' not in l:
            incomment = True; continue
        if incomment:
            if '-/' in l:
                incomment = False
            continue
        code = l.split('--')[0]
        if 'Classical.' in code:
            hits.append((i, code.strip()[:90]))
    print('(3) %s: lines with `Classical.` outside comments: %d' % (short(n), len(hits)))
    for i, c in hits:
        print('      line %d: %s' % (i, c))
