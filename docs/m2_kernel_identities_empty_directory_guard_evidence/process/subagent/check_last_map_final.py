"""check_last_map_final.py -- Phase 5 step 4 (kie): checks the final map A/last_map_final.tsv before the tree is
built from it. Reads only; writes OUT (mode 'x'), prints it, exits 1 on any problem.
Checks: every line has two fields; no destination twice; every source exists, is a regular file and lies in A (the
one exception: this check's own output, which is written last, by this script); no forbidden suffix (.lean .olean
.ilean .ndjson); every destination lies in the evidence folder or is the report file; none exists in the repository
yet (the evidence folder holds the fourteen outputs of the run and the session's placed tree now); no destination
equals a path of the session's manifest (SP/kie_stage_1/MANIFEST.txt) or is a folder of one or lies beneath one;
none is process/inventory.txt (placed last, in step 5); none is one of the fourteen outputs; the report file's source
is A/main_text_v2.md. Sizes per folder and in all.
Usage: python3 -I check_last_map_final.py OUT.txt      ASCII."""
import os, sys

SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
A = SP + '/kie'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVR = 'docs/m2_kernel_identities_empty_directory_guard_evidence'
REPORT = 'docs/m2_kernel_identities_empty_directory_guard_' + 're' + 'port.md'
FORBIDDEN = ('.lean', '.olean', '.ilean', '.ndjson')
OUTPUTS = ['toolchain.txt', 'kernel_axiom_audit.txt', 'theorem_statements.txt', 'highways_kernel_axiom_audit.txt',
           'highways_theorem_statements.txt', 'plateau_kernel_axiom_audit.txt', 'plateau_theorem_statements.txt',
           'plateau_separation_kernel_axiom_audit.txt', 'plateau_separation_theorem_statements.txt',
           'plateau_first_contact_kernel_axiom_audit.txt', 'plateau_first_contact_theorem_statements.txt',
           'plateau_terminal_sliding_kernel_axiom_audit.txt', 'plateau_terminal_sliding_theorem_statements.txt',
           'plateau_terminal_sliding_kernel_identities.txt']
SELF = os.path.realpath(os.path.abspath(sys.argv[1]))
OUT = open(sys.argv[1], 'x', encoding='utf-8')
problems = []


def say(s=''):
    OUT.write(s + '\n')
    print(s)


rows = []
for n, line in enumerate(open(A + '/last_map_final.tsv', encoding='utf-8').read().split('\n'), 1):
    if not line:
        continue
    parts = line.split('\t')
    if len(parts) != 2 or not parts[0] or not parts[1]:
        problems.append(f'line {n}: not two fields')
        continue
    rows.append((n, parts[0], parts[1]))
dests = [d for _, d, _ in rows]
for d in sorted(set(dests)):
    if dests.count(d) > 1:
        problems.append(f'destination twice: {d}')
session = [l.split('  ')[2] for l in open(SP + '/kie_stage_1/MANIFEST.txt', encoding='utf-8') if l.strip()]
sizes, deferred = {}, []
for n, d, s in rows:
    p = os.path.realpath(os.path.join(SP, s))
    if d.endswith(FORBIDDEN):
        problems.append(f'forbidden suffix: {d}')
    if not (d == REPORT or d.startswith(EVR + '/')) or '/../' in d:
        problems.append(f'outside the evidence folder and the report file: {d}')
    if os.path.lexists(os.path.join(REPO, d)):
        problems.append(f'exists already in the repository: {d}')
    if d == EVR + '/process/inventory.txt' or d in [EVR + '/' + o for o in OUTPUTS]:
        problems.append(f'not a file of this tree: {d}')
    for q in session:
        if d == q or q.startswith(d + '/') or d.startswith(q + '/'):
            problems.append(f'collision with the session\'s manifest: {d} <-> {q}')
    if not p.startswith(A + os.sep):
        problems.append(f'line {n}: source outside A: {s}')
    elif p == SELF:
        deferred.append(d)
    elif not os.path.isfile(p) or os.path.islink(os.path.join(SP, s)):
        problems.append(f'line {n}: source missing or not a regular file: {s}')
    else:
        sizes[d] = os.path.getsize(p)
report_rows = [s for _, d, s in rows if d == REPORT]
if report_rows != ['kie/main_text_v2.md']:
    problems.append(f'the report file\'s source is not kie/main_text_v2.md: {report_rows}')
folders = {}
for d, b in sizes.items():
    f = os.path.dirname(d)
    folders.setdefault(f, [0, 0])
    folders[f][0] += 1
    folders[f][1] += b
say(f'final map: {len(rows)} rows; sources present: {len(sizes)}; written last by this script: {deferred}')
for f in sorted(folders):
    say(f'  {f}/: {folders[f][0]} files, {folders[f][1]} bytes')
say(f'  in all (without this output): {len(sizes)} files, {sum(sizes.values())} bytes')
say(f'the session\'s manifest: {len(session)} paths; collisions with it: '
    f'{sum(1 for p in problems if p.startswith("collision"))}')
say(f'problems: {len(problems)}')
for p in problems:
    say('  ' + p)
OUT.close()
sys.exit(1 if problems else 0)
