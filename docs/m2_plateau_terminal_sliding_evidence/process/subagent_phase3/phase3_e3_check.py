#!/usr/bin/env python3
"""Phase 3, Task 2 evidence: the evidence README's sentence (lines 106-108)
"103 directories under `docs`, 5,971 tracked files in the session's hash list,
... 80 of them are archives that the verifier protects".

Reads (never writes anything but stdout):
  - the session's baseline hash lists in SP/baseline_pts (archives_tracked.sha256,
    archives_all.txt) -- paths and hashes only, no file contents of docs/;
  - the edited verifier scripts/verify_parity.sh (its `historical = [...]` list).
Prints counts and set comparisons.
"""
import ast
import re
import sys
from pathlib import Path

SP = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
B = SP / 'baseline_pts'
VERIFIER = Path('/Users/liamwelsh/Claude/turmite-lean/scripts/verify_parity.sh')

tracked = (B / 'archives_tracked.sha256').read_text().splitlines()
paths = []
for line in tracked:
    if not line.strip():
        continue
    m = re.match(r'^[0-9a-f]{64}  (.+)$', line)
    if not m:
        print('UNPARSED LINE:', line[:120])
        continue
    paths.append(m.group(1))
print('archives_tracked.sha256: lines with a hash =', len(paths))
tops = sorted({p.split('/')[1] for p in paths if p.startswith('docs/') and p.count('/') >= 2})
print('distinct first-level directories under docs/ holding tracked files =', len(tops))
outside = [p for p in paths if not p.startswith('docs/')]
print('paths not under docs/ =', len(outside))
files_directly_in_docs = [p for p in paths if p.startswith('docs/') and p.count('/') == 1]
print('files directly in docs/ (no subdirectory) =', len(files_directly_in_docs))

all_txt = (B / 'archives_all.txt').read_text().splitlines()
all_entries = [l.strip() for l in all_txt if l.strip()]
print('archives_all.txt: non-empty lines =', len(all_entries))
print('  first three:', all_entries[:3])

text = VERIFIER.read_text()
m = re.search(r"^historical = (\[.*?\])\s*$", text, re.S | re.M)
if not m:
    print('historical list not found')
    sys.exit(1)
hist = ast.literal_eval(m.group(1))
print('verifier historical list: entries =', len(hist), '; distinct =', len(set(hist)))
hist_names = {h.split('/', 1)[1] if h.startswith('docs/') else h for h in hist}
not_docs = [h for h in hist if not h.startswith('docs/')]
print('historical entries not under docs/ =', not_docs)
nested = [h for h in hist if h.startswith('docs/') and h.count('/') != 1]
print('historical entries not first-level under docs/ =', nested)
in_tops = sorted(hist_names & set(tops))
not_in_tops = sorted(hist_names - set(tops))
print('historical entries among the tracked first-level docs directories =', len(in_tops))
print('historical entries NOT among them =', not_in_tops)
tops_not_hist = sorted(set(tops) - hist_names)
print('tracked first-level docs directories NOT in the historical list =', len(tops_not_hist))
for t in tops_not_hist:
    print('   ', t)
# what does archives_all.txt hold, relative to tops?
norm_all = {e.rstrip('/').split('/', 1)[1] if e.startswith('docs/') else e.rstrip('/') for e in all_entries}
print('archives_all.txt entries equal to the tracked first-level set:', norm_all == set(tops))
print('archives_all.txt minus tracked set:', sorted(norm_all - set(tops))[:10])
print('tracked set minus archives_all.txt:', sorted(set(tops) - norm_all)[:10])
