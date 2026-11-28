"""last_map_check.py -- Phase 2 step 7: checks the placement map A/last_map_draft.tsv (one line per file the subagent
will place: <repository-relative destination> TAB <source path relative to SP>) and lists A/last_map_pending.txt.
Checks: every line has two fields; every source exists under SP and is a regular file (no symlink); no destination
twice; no destination with a forbidden suffix (.lean .olean .ilean .ndjson); every destination lies under
docs/m2_audit_names_guard_identity_anchor_e_evidence/ or is docs/m2_audit_names_guard_identity_anchor_e_report.md;
no destination exists in the repository yet; no source name contains "report"; sizes. Prints the files and bytes by
destination folder. Read only.
Usage: python3 -I last_map_check.py SP REPO MAP PENDING
"""
import os, sys
from collections import defaultdict

SP, REPO, MAP, PENDING = sys.argv[1:5]
EVREL = 'docs/m2_audit_names_guard_identity_anchor_e_evidence/'
REPREL = 'docs/m2_audit_names_guard_identity_anchor_e_report.md'
FORBIDDEN = ('.lean', '.olean', '.ilean', '.ndjson')
rows, problems = [], []
for n, line in enumerate(open(MAP, encoding='utf-8').read().splitlines(), 1):
    if not line.strip() or line.startswith('#'):
        continue
    parts = line.split('\t')
    if len(parts) != 2:
        problems.append(f'line {n}: not two TAB-separated fields: {line!r}')
        continue
    rows.append((n, parts[0], parts[1]))
dests = [d for _, d, _ in rows]
dup = sorted({d for d in dests if dests.count(d) > 1})
if dup:
    problems.append(f'destinations twice: {dup}')
total = 0
by_folder = defaultdict(lambda: [0, 0])
for n, d, s in rows:
    src = os.path.join(SP, s)
    if not (os.path.isfile(src) and not os.path.islink(src)):
        problems.append(f'line {n}: source missing or not a regular file: {s}')
        continue
    if d.endswith(FORBIDDEN):
        problems.append(f'line {n}: forbidden suffix: {d}')
    if not (d.startswith(EVREL) or d == REPREL) or '/../' in d or d.startswith('/'):
        problems.append(f'line {n}: destination outside EV and the report file: {d}')
    if os.path.lexists(os.path.join(REPO, d)):
        problems.append(f'line {n}: destination exists already: {d}')
    if 'report' in os.path.basename(s).lower():
        problems.append(f'line {n}: source name contains "report": {s}')
    size = os.path.getsize(src)
    total += size
    folder = os.path.dirname(d)
    by_folder[folder][0] += 1
    by_folder[folder][1] += size
print(f'map {MAP}: {len(rows)} files, {total} bytes')
for folder in sorted(by_folder):
    print(f'  {folder}/: {by_folder[folder][0]} files, {by_folder[folder][1]} bytes')
pending = [l for l in open(PENDING, encoding='utf-8').read().splitlines() if l.strip() and not l.startswith('#')]
print(f'pending ({PENDING}): {len(pending)} entries')
for l in pending:
    print(f'  {l}')
print(f'problems: {len(problems)}')
for p in problems:
    print(f'  {p}')
print('RESULT: ' + ('MAP OK' if not problems else 'MAP HAS PROBLEMS'))
sys.exit(0 if not problems else 1)
