#!/usr/bin/env python3
"""annotate_changes_v1_to_v2.py (Phase 4, Task 1; written by the subagent, Claude Opus 5.5; run with python3 -I).

Writes A/changes_main_v1_to_v2.txt: the unified diff (`diff -u`) of A/main_text_v1.md against A/main_text_v2.md,
read from A/changes_main_v1_to_v2_raw.txt and copied unchanged, with one line above each hunk saying which of the
session's findings R1-R12 (IN4/session_review_of_main_text.txt) it answers. The labels were assigned after reading the
seven hunks; the script asserts their number and the first changed text of each hunk.
"""
import sys
from pathlib import Path

A = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
         'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/pts')
RAW = A / 'changes_main_v1_to_v2_raw.txt'
OUT = A / 'changes_main_v1_to_v2.txt'
if OUT.exists():
    sys.exit('refusing: %s exists' % OUT)

LABELS = [
    ('@@ -1,6 +1,6 @@', '-Branch `lean/m2-plateau-terminal-sliding-2026-11-27`',
     'R6 (head, last sentence: the network sentence rests on the audits of the first three phases)'),
    ('@@ -49,7 +49,7 @@', '-Legend: O =', 'R5 (the legend names the generator at its final path)'),
    ('@@ -148,7 +148,7 @@', '-**Outcome.**', 'R4 (the dates of both time ranges; the source of "28 of 28")'),
    ('@@ -162,7 +162,7 @@', '-- (f)', 'R12 (each existential determined by its equation)'),
    ('@@ -180,7 +180,7 @@', '-| after the docstring correction (step 0a)', 'R5 (the step-0a files at their final paths)'),
    ('@@ -188,15 +188,16 @@', '-| exporter and nanoda',
     'R5 (the nanoda row; the step-8 row), R7 (the third state check; the new row of citation checks), R3 (earlier '
     'evidence: the eleven outputs written again; 254 inherited and 4 new modules), R9 (the state is dated; where the '
     'later files are listed)'),
    ('@@ -206,24 +207,18 @@', '-**Who wrote what.**',
     'R11 (Who wrote what), R5 and R6 (Reviews), R5 and R10 (Failures: the draft\'s generator; the first lines of '
     'failures_and_reruns.txt; the addendum), R8 and R1 (Breaches: the session\'s audit of the third phase; the eight '
     'multi-call messages), R2 (the session\'s failures by reference to its last list, with its corrected item)'),
]
lines = RAW.read_text(encoding='utf-8').split('\n')
hunk_idx = [k for k, l in enumerate(lines) if l.startswith('@@')]
assert len(hunk_idx) == len(LABELS), (len(hunk_idx), len(LABELS))
out = ['Diff of main_text_v1.md (the draft, sha256 8c9fd719d715fc5a38d76a29822202bbf22d09789bba35394b570588e84d4731) '
       'against main_text_v2.md (the final text), made by `diff -u` (A/changes_main_v1_to_v2_raw.txt, copied unchanged '
       'below); a line "## answers ..." above each hunk names the findings of the session\'s review that it answers.',
       '']
j = 0
for k, l in enumerate(lines):
    if l.startswith('@@'):
        head, first_changed, label = LABELS[j]
        assert l.startswith(head), (l, head)
        nxt = next(m for m in lines[k + 1:] if m.startswith('-') or m.startswith('+'))
        assert nxt.startswith(first_changed), (j, nxt[:60], first_changed)
        out.append('## answers ' + label)
        j += 1
    out.append(l)
OUT.write_text('\n'.join(out), encoding='utf-8')
print('hunks: %d; labels: %d; wrote %s' % (len(hunk_idx), j, OUT))
