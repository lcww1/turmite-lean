#!/usr/bin/env python3
"""annotate_changes_v2_to_v3.py (Phase 4, second part; written by the subagent, Claude Opus 5.5; run with python3 -I).

Writes A/changes_main_v2_to_v3.txt: the unified diff (`diff -u`) of A/main_text_v2.md against A/main_text_v3.md, read
from A/changes_main_v2_to_v3_raw.txt and copied unchanged, with one line above each hunk saying which of the findings
F1-F3 of the session's Phase 4b brief it answers. The label of a hunk is found from its added lines (F1: "corrects that
sentence"; F2: the new breach sentence; F3: the third check's output named in the row); the script asserts that the
hunks are the two expected ones and that every finding is answered exactly once.
"""
import sys
from pathlib import Path

A = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
         'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/pts')
RAW = A / 'changes_main_v2_to_v3_raw.txt'
OUT = A / 'changes_main_v2_to_v3.txt'
if OUT.exists():
    sys.exit('refusing: %s exists' % OUT)

MARKERS = [
    ('F1', 'corrects that sentence.', 'F1 ("corrects that line" becomes "corrects that sentence")'),
    ('F2', '- In the third phase it edited its own scratch files in place',
     'F2 (the breach list gains the rule-11 sentence, the subagent\'s conduct log as its source)'),
    ('F3', '`process/report_versions/cite_check_main_v3_out.txt`',
     'F3 (the row of the citation checks names the check of the final text and the session\'s own check)'),
]
lines = RAW.read_text(encoding='utf-8').split('\n')
starts = [k for k, l in enumerate(lines) if l.startswith('@@')]
assert len(starts) == 2, len(starts)
labels = []
for n, k in enumerate(starts):
    end = starts[n + 1] if n + 1 < len(starts) else len(lines)
    added = [l[1:] for l in lines[k + 1:end] if l.startswith('+')]
    found = [(f, desc) for f, marker, desc in MARKERS if any(marker in a for a in added)]
    assert found, k
    labels.append(found)
assert [[f for f, _ in x] for x in labels] == [['F3'], ['F1', 'F2']], labels
out = ['Diff of main_text_v2.md (sha256 a725b317f91cc570312a80d7acaa642d8704b71fbb91987919a9121ca5bd02b4) against '
       'main_text_v3.md (the final text), made by `diff -u` (A/changes_main_v2_to_v3_raw.txt, copied unchanged below); a '
       'line "## answers ..." above each hunk names the findings F1-F3 of the session\'s Phase 4b brief that it answers.',
       '']
j = 0
for k, l in enumerate(lines):
    if l.startswith('@@'):
        out.append('## answers ' + '; '.join(desc for _, desc in labels[j]))
        j += 1
    out.append(l)
OUT.write_text('\n'.join(out), encoding='utf-8')
print('hunks: %d; labels: %s; wrote %s' % (len(starts), [[f for f, _ in x] for x in labels], OUT))
