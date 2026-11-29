"""phase5_session_placement_check.py -- Phase 5 step 3 (kie), read only, after the placement of the session's tree:
every file of SP/kie_stage_1/MANIFEST.txt is in place in the repository with its sha256, its size and mode 644, and
every directory that the placement made has mode 755; the fourteen outputs of the production run are unchanged (their
sha256 against A/after_run_checks_output.txt, which recorded them after the run); EV holds exactly the fourteen and
the manifest's files; no link and no forbidden suffix in EV. Writes OUT (mode 'x'), prints it, exits 1 on any problem.
Usage: python3 -I phase5_session_placement_check.py OUT.txt      ASCII."""
import hashlib, os, re, stat, sys, time

SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
A = SP + '/kie'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVR = 'docs/m2_kernel_identities_empty_directory_guard_evidence'
EV = os.path.join(REPO, EVR)
FORBIDDEN = ('.lean', '.olean', '.ilean', '.ndjson')
OUT = open(sys.argv[1], 'x', encoding='utf-8')
problems = []


def say(s=''):
    OUT.write(s + '\n')
    print(s)


say(f'phase5_session_placement_check.py -- {time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime())}')
manifest = {}
for line in open(SP + '/kie_stage_1/MANIFEST.txt', encoding='utf-8'):
    if line.strip():
        sha, size, path = line.split('  ')[:3]
        manifest[path] = (sha, int(size))
ok = 0
for path, (sha, size) in manifest.items():
    p = os.path.join(REPO, path)
    if not os.path.isfile(p) or os.path.islink(p):
        problems.append(f'not in place: {path}')
        continue
    data = open(p, 'rb').read()
    mode = stat.S_IMODE(os.lstat(p).st_mode)
    if hashlib.sha256(data).hexdigest() != sha or len(data) != size or mode != 0o644:
        problems.append(f'differs from its manifest line (sha256, size or mode {oct(mode)}): {path}')
    else:
        ok += 1
say(f'manifest files in place with their sha256, size and mode 644: {ok} of {len(manifest)}')
# the fourteen outputs of the run, against the sha256 recorded after the run
recorded = {}
for line in open(A + '/after_run_checks_output.txt', encoding='utf-8'):
    m = re.match(r'ok   (\S+): cmp .* sha256 EV ([0-9a-f]{64}) ', line)
    if m:
        recorded[m.group(1)] = m.group(2)
    m = re.search(r'the stream is BYTE-IDENTICAL .* sha256 ([0-9a-f]{64}) vs', line)
    if m:
        recorded['plateau_terminal_sliding_kernel_identities.txt'] = m.group(1)
same = 0
for name, sha in sorted(recorded.items()):
    data = open(os.path.join(EV, name), 'rb').read()
    if hashlib.sha256(data).hexdigest() == sha:
        same += 1
    else:
        problems.append(f'run output changed: {name}')
say(f'the run\'s outputs recorded after the run: {len(recorded)}; unchanged now: {same}')
# EV as a whole
files, links, dirs_bad, bad_suffix = [], [], [], []
for dp, dn, fn in os.walk(EV):
    if stat.S_IMODE(os.lstat(dp).st_mode) != 0o755:
        dirs_bad.append((os.path.relpath(dp, REPO), oct(stat.S_IMODE(os.lstat(dp).st_mode))))
    for x in dn + fn:
        if os.path.islink(os.path.join(dp, x)):
            links.append(os.path.relpath(os.path.join(dp, x), REPO))
    for f in fn:
        rel = os.path.relpath(os.path.join(dp, f), REPO)
        files.append(rel)
        if rel.endswith(FORBIDDEN):
            bad_suffix.append(rel)
expected = set(manifest) | {EVR + '/' + n for n in recorded}
say(f'EV holds {len(files)} files; expected {len(expected)} (the {len(recorded)} outputs and the {len(manifest)} manifest files)')
if set(files) != expected:
    problems.append(f'EV differs: extra {sorted(set(files) - expected)}; missing {sorted(expected - set(files))}')
problems += [f'link: {l}' for l in links] + [f'forbidden suffix: {b}' for b in bad_suffix]
problems += [f'directory mode {m}: {d}' for d, m in dirs_bad]
say(f'links {len(links)}; forbidden suffixes {len(bad_suffix)}; directories of a mode other than 755: {len(dirs_bad)}')
say(f'problems: {len(problems)}')
for p in problems:
    say('  ' + p)
OUT.close()
sys.exit(1 if problems else 0)
