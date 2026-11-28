#!/usr/bin/env python3
"""Phase 3, Task 1 preparation: print named lines (with one line of context after) of named repository
files, for the tags of the report draft. Reads only the files listed below (no closed module is among them)."""
from pathlib import Path

REPO = Path('/Users/liamwelsh/Claude/turmite-lean')
WANT = {
    'TurmiteLean/Highways/PlateauFirstContact/Contact.lean': [52, 57, 139, 148, 159, 168],
    'TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean': [70, 97, 113, 123, 139, 174, 203, 240],
    'TurmiteLean/Highways/PlateauSeparation/Shadow.lean': [51, 55, 85, 109],
    'TurmiteLean/Parity/ReturnDataBridge.lean': [57, 64],
    'TurmiteLean/Parity/StageRecord.lean': [35],
    'TurmiteLean/Parity/ChangeClassification.lean': [135, 144, 163],
    'TurmiteLean/Parity/ComponentToggle.lean': [98, 316],
    'TurmiteLean/Parity/Companions.lean': [41, 117],
    'TurmiteLean/Parity/DecisionDomains.lean': [68, 71],
    'TurmiteLean/Parity/Lap.lean': [167],
}
for rel, nums in WANT.items():
    lines = (REPO / rel).read_text().splitlines()
    print('=== %s (%d lines)' % (rel, len(lines)))
    for n in nums:
        for m in (n, n + 1):
            print('%5d| %s' % (m, lines[m - 1][:230]))
