"""check_map.py -- checks the draft placement map of this milestone (Phase 2 step 6, kie). Reads only; writes its
output file (mode 'x').
  A/last_map_draft.tsv   <repository-relative destination><TAB><source path relative to SP>, one line per file that
                         the subagent will place and that exists now
  A/last_map_pending.txt one repository-relative destination per line (a TAB and a note may follow): files the
                         subagent will place that exist only later
Checks: every line well formed; every source exists, is a regular file and lies under SP; no destination twice (map
and pending together); no destination with a forbidden suffix (.lean .olean .ilean .ndjson); every destination lies in
the evidence folder or is the report file; none exists yet in the repository; sizes per file, per folder and in all.
Usage: python3 -I check_map.py OUT.txt      ASCII."""
import os, sys

SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVR = 'docs/m2_kernel_identities_empty_directory_guard_evidence'
REPORT = 'docs/m2_kernel_identities_empty_directory_guard_' + 're' + 'port.md'
FORBIDDEN = ('.lean', '.olean', '.ilean', '.ndjson')
OUT = open(sys.argv[1], 'x', encoding='utf-8')
problems = []


def say(s=''):
    OUT.write(s + '\n')
    print(s)


rows, pending = [], []
for n, line in enumerate(open(os.path.join(SP, 'kie', 'last_map_draft.tsv'), encoding='utf-8').read().split('\n'), 1):
    if not line:
        continue
    parts = line.split('\t')
    if len(parts) != 2 or not parts[0] or not parts[1]:
        problems.append(f'map line {n}: not two fields: {line!r}')
        continue
    rows.append((n, parts[0], parts[1]))
for n, line in enumerate(open(os.path.join(SP, 'kie', 'last_map_pending.txt'), encoding='utf-8').read().split('\n'), 1):
    if line:
        pending.append((n, line.split('\t')[0]))
dests = [d for _, d, _ in rows] + [d for _, d in pending]
for d in sorted(set(dests)):
    if dests.count(d) > 1:
        problems.append(f'destination listed {dests.count(d)} times: {d}')
for d in dests:
    if d.endswith(FORBIDDEN):
        problems.append(f'forbidden suffix: {d}')
    if not (d == REPORT or d.startswith(EVR + '/')) or '/../' in d or d.startswith('/'):
        problems.append(f'outside the evidence folder and the report file: {d}')
    if os.path.lexists(os.path.join(REPO, d)):
        problems.append(f'exists already in the repository: {d}')
sizes = {}
for n, d, s in rows:
    p = os.path.realpath(os.path.join(SP, s))
    if not p.startswith(SP + os.sep):
        problems.append(f'map line {n}: source outside SP: {s}')
    elif not os.path.isfile(p) or os.path.islink(os.path.join(SP, s)):
        problems.append(f'map line {n}: source missing or not a regular file: {s}')
    else:
        sizes[d] = os.path.getsize(p)
folders = {}
for d, b in sizes.items():
    f = os.path.dirname(d)
    folders.setdefault(f, [0, 0])
    folders[f][0] += 1
    folders[f][1] += b
say(f'map: {len(rows)} files that exist now; pending: {len(pending)} files that exist only later')
for f in sorted(folders):
    say(f'  {f}/: {folders[f][0]} files, {folders[f][1]} bytes')
say(f'  in all: {len(sizes)} files, {sum(sizes.values())} bytes; largest {max(sizes.items(), key=lambda x: x[1]) if sizes else None}')
for _, d in pending:
    say(f'  pending: {d}')
say(f'problems: {len(problems)}')
for p in problems:
    say('  ' + p)
OUT.close()
sys.exit(1 if problems else 0)
