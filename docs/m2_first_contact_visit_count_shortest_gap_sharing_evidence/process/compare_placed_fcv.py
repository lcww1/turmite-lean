#!/usr/bin/env python3
"""Orchestrator (fcv, first-contact visit counts and sharing at v = u + rho + 3): read-only comparison of the files placed in the
repository with a staging tree and its evidence manifest.

usage: python3 -I compare_placed_fcv.py <staging root (.../fcv_stage_<N>)> [rows]

Checks: (1) every staged path is placed in the repository as a regular file, identical to the staged file (sha256,
size), mode 644; (2) the evidence folder holds exactly the staged evidence paths — nothing else (in this round the
accepted verifier ran in a disposable checkout, so its fourteen outputs reach the folder through the staging tree); no link; no forbidden suffix; no .DS_Store; directories mode 755; empty files
listed; (3) every line of the placed evidence manifest matches its file (sha256, size), the manifest is sorted by
path and covers exactly every milestone file except itself (the untracked milestone files, by `git ls-files --others`
restricted to the four milestone locations); (4) the seven frozen source files and the verbatim record against their
accepted digests. With `rows` it also prints, for the commit check, one line per milestone file: mode, TAB, blob id
(`git hash-object --stdin-paths`, which writes nothing), TAB, path. Reads only; writes nothing; displays no content."""
import hashlib, os, stat, subprocess, sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
EV = 'docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence'
REPORT = 'docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md'
OWN = ['TurmiteLean/Highways/PlateauFirstContactVisitCount', 'scripts/plateau_first_contact_visit_count', EV, REPORT,
       'docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md']
FROZEN = {
    'docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md': 'c2f6924e893279225015cf38730f988fd3e41d20e6b8facb659822a03f4ba46f',
    'TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean': '778ca1abb9b8296e2a8cff497147a3cbdce9212cf9d1e8b9460e093ebf59af24',
    'TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean': '54ed2379627457b7e85eff0373b5eb40083395feb546a5d4f342c8f503fb4731',
    'scripts/plateau_first_contact_visit_count/KernelAudit.lean': '8db9becda82eba90e6219d6cccbe742ff481ddc54d17de9e01ef21866d887405',
    'scripts/plateau_first_contact_visit_count/TheoremStatements.lean': '8482b2cae9514b0ce252903cc209a751d37060d4d1dad995611ce7e5d89d4d5d',
    'scripts/plateau_first_contact_visit_count/check_outputs.py': '6503b4ff7277072afd12606f9ad3fe4e29c10bd87ec14c8a115f0492a9e1b040',
    'scripts/plateau_first_contact_visit_count/expected_theorem_statements.txt': '7cf81706b86fe01179ffb1f700e8b2944fde809f40f1253721907e670b1f5aeb',
    'scripts/plateau_first_contact_visit_count/verify_plateau_first_contact_visit_count.sh': '7001b8dd36ba9bccd0a356213098f0d994584d6b233f8c875fccdb4fe9a6bc26',
}
FOURTEEN = ['toolchain.txt', 'kernel_axiom_audit.txt', 'theorem_statements.txt'] + [
    p + s for p in ('highways_', 'plateau_', 'plateau_separation_', 'plateau_first_contact_', 'plateau_terminal_sliding_')
    for s in ('kernel_axiom_audit.txt', 'theorem_statements.txt')] + ['plateau_terminal_sliding_kernel_identities.txt']


def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


stage = sys.argv[1].rstrip('/')
root = stage + '/place'
staged = [l.rstrip('\n') for l in open(stage + '/staged_paths.txt', encoding='utf-8') if l.strip()]
bad = []
for p in staged:
    q, s = REPO + '/' + p, root + '/' + p
    ok = os.path.isfile(q) and not os.path.islink(q) and os.path.isfile(s)
    if ok:
        ok = sha(q) == sha(s) and os.path.getsize(q) == os.path.getsize(s) and stat.S_IMODE(os.stat(q).st_mode) == 0o644
    if not ok:
        bad.append(p)
print('(1) staged paths: %d | placed and identical to the staged file (sha256, size), mode 644: %d %s' % (
    len(staged), len(staged) - len(bad), bad[:6]))
extra_stage = []
for dp, dn, fn in os.walk(root):
    for f in fn:
        rel = os.path.relpath(os.path.join(dp, f), root)
        if rel not in staged:
            extra_stage.append(rel)
print('    files of the staging tree that the list of staged paths does not name: %d %s' % (len(extra_stage), extra_stage[:5]))

files, dirs = [], []
for dp, dn, fn in os.walk(REPO + '/' + EV):
    dirs.append(dp)
    for f in fn:
        files.append(os.path.relpath(os.path.join(dp, f), REPO))
want = set(p for p in staged if p.startswith(EV + '/'))
fourteen = [n for n in FOURTEEN if EV + '/' + n in want]
print('(2) evidence folder: %d files in %d directories | exactly the staged evidence paths: %s | of the fourteen verifier output names at its top level: %d' % (
    len(files), len(dirs), set(files) == want, len(fourteen)))
for p in sorted(set(files) - want)[:8]:
    print('    NOT EXPECTED:', p)
for p in sorted(want - set(files))[:8]:
    print('    MISSING:', p)
print('    links: %d | files not mode 644: %d | directories not mode 755: %d | forbidden suffix or .DS_Store: %s' % (
    sum(1 for f in files if os.path.islink(REPO + '/' + f)),
    sum(1 for f in files if stat.S_IMODE(os.lstat(REPO + '/' + f).st_mode) != 0o644),
    sum(1 for d in dirs if stat.S_IMODE(os.stat(d).st_mode) != 0o755),
    [f for f in files if f.endswith(('.lean', '.olean', '.ilean', '.ndjson', '.DS_Store'))]))
print('    empty files: %s' % sorted(f[len(EV) + 1:] for f in files if os.path.getsize(REPO + '/' + f) == 0))
print('    names with a character outside [A-Za-z0-9_.-]: %s' % [f for f in files if any(
    c not in 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_.-/' for c in f)])

man_path = REPO + '/' + EV + '/MANIFEST.sha256'
rows = [l.split('  ', 2) for l in open(man_path, encoding='utf-8').read().splitlines()]
badm = [r[2] for r in rows if not os.path.isfile(REPO + '/' + r[2]) or sha(REPO + '/' + r[2]) != r[0]
        or os.path.getsize(REPO + '/' + r[2]) != int(r[1])]
others = subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'ls-files', '--others', '--exclude-standard', '-z', '--'] + OWN,
                        capture_output=True, check=True).stdout.decode().split('\0')
others = set(o for o in others if o)
covered = set(r[2] for r in rows)
print('(3) manifest: %d lines, sha256 %s | lines not matching their file: %d %s | sorted by path: %s' % (
    len(rows), sha(man_path), len(badm), badm[:5], [r[2] for r in rows] == sorted(r[2] for r in rows)))
print('    untracked milestone files (git, the four milestone locations and the report): %d | the manifest covers exactly these except itself: %s' % (
    len(others), covered == others - {EV + '/MANIFEST.sha256'}))
for p in sorted(others - covered - {EV + '/MANIFEST.sha256'})[:8]:
    print('    NOT IN THE MANIFEST:', p)
for p in sorted(covered - others)[:8]:
    print('    IN THE MANIFEST BUT NOT AN UNTRACKED MILESTONE FILE:', p)
okf = [p for p, h in FROZEN.items() if os.path.isfile(REPO + '/' + p) and sha(REPO + '/' + p) == h]
print('(4) the record and the seven frozen source files with their accepted digests: %d of %d' % (len(okf), len(FROZEN)))
print('    report: %d bytes, sha256 %s | evidence bytes: %d' % (
    os.path.getsize(REPO + '/' + REPORT), sha(REPO + '/' + REPORT), sum(os.path.getsize(REPO + '/' + f) for f in files)))
if len(sys.argv) > 2 and sys.argv[2] == 'rows':
    paths = sorted(others)
    out = subprocess.run(['git', '-C', REPO, 'hash-object', '--stdin-paths'], input='\n'.join(REPO + '/' + p for p in paths) + '\n',
                         capture_output=True, text=True, check=True).stdout.split()
    assert len(out) == len(paths)
    for p, b in zip(paths, out):
        print('ROW\t100644\t%s\t%s' % (b, p))
