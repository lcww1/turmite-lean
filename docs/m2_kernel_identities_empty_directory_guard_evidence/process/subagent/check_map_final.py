"""check_map_final.py -- checks the FINAL placement map of this milestone (Phase 3 step 3, kie). Reads only; writes its
output file (mode 'x'). It is check_map.py of Phase 2 with the final file names and one more check.
  A/last_map.tsv               <repository-relative destination><TAB><source path relative to SP>, one line per file
                               that the subagent will place and that exists now
  A/last_map_pending_final.txt one repository-relative destination per line (a TAB and a note follow): files of the
                               subagent's that exist only at the placement
  IN3/session_tree_plan.txt    the session's staging-tree plan: every line beginning 'EV/' names one of its paths (a
                               path ending '/...' names a folder that the session fills later)
Checks: every line well formed; every source exists, is a regular file and lies under SP; no destination twice (map
and pending together); no destination with a forbidden suffix (.lean .olean .ilean .ndjson); every destination lies
in the evidence folder or is the report file; none exists yet in the repository; NO destination equals a path of the
session's plan, lies beneath one of its folders, or is a folder (a prefix ending '/') of one of its paths; sizes per
file, per folder and in all.
Usage: python3 -I check_map_final.py OUT.txt      ASCII."""
import os, sys

SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVR = 'docs/m2_kernel_identities_empty_directory_guard_evidence'
REPORT = 'docs/m2_kernel_identities_empty_directory_guard_' + 're' + 'port.md'
PLAN = os.path.join(SP, 'kie_inputs_phase3', 'session_tree_plan.txt')
FORBIDDEN = ('.lean', '.olean', '.ilean', '.ndjson')
OUT = open(sys.argv[1], 'x', encoding='utf-8')
problems = []


def say(s=''):
    OUT.write(s + '\n')
    print(s)


rows, pending = [], []
for n, line in enumerate(open(os.path.join(SP, 'kie', 'last_map.tsv'), encoding='utf-8').read().split('\n'), 1):
    if not line:
        continue
    parts = line.split('\t')
    if len(parts) != 2 or not parts[0] or not parts[1]:
        problems.append(f'map line {n}: not two fields: {line!r}')
        continue
    rows.append((n, parts[0], parts[1]))
for n, line in enumerate(open(os.path.join(SP, 'kie', 'last_map_pending_final.txt'), encoding='utf-8').read().split('\n'), 1):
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
# the session's plan
plan_files, plan_dirs = [], []
for line in open(PLAN, encoding='utf-8').read().split('\n'):
    if line.startswith('EV/'):
        tok = line.split()[0]
        path = EVR + tok[2:]
        if path.endswith('/...'):
            plan_dirs.append(path[:-4])
        else:
            plan_files.append(path)
mine = set(dests)
collisions = []
for d in sorted(mine):
    for q in plan_files:
        if d == q or q.startswith(d + '/') or d.startswith(q + '/'):
            collisions.append(f'{d} <-> {q}')
    for q in plan_dirs:
        if d == q or d.startswith(q + '/') or q.startswith(d + '/'):
            collisions.append(f'{d} <-> {q}/...')
problems += [f'collision with the session\'s plan: {c}' for c in collisions]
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
say(f'the session\'s plan: {len(plan_files)} paths and {len(plan_dirs)} folders read from {PLAN}; collisions with this '
    f'map and its pending list: {len(collisions)}')
say(f'problems: {len(problems)}')
for p in problems:
    say('  ' + p)
OUT.close()
sys.exit(1 if problems else 0)
