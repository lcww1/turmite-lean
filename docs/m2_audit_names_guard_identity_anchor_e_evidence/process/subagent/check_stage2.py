# check_stage2.py -- Phase 5 second part, steps 2 and 3: the session's staging tree (SP/nfa_stage_2) against its
# manifest, BEFORE its placement, and its files in the repository AFTER the placement. Reads the tree and the
# repository; writes only the reference file named on its command line (mode 'x'); prints its result.
#   before: python3 -I check_stage2.py before ST REPO IN5B_TEXTS THIRTEEN_REF_OUT
#     every file under ST/place has the sha256 and size of its manifest line; the manifest lists exactly those files;
#     every path begins with the evidence folder; no forbidden suffix; no link; files 644, directories 755; no
#     destination exists in REPO; README.md and process/commit_message.txt equal IN5B/texts byte for byte; EV holds
#     exactly the thirteen outputs, whose sha256 and size go to THIRTEEN_REF_OUT.
#   after:  python3 -I check_stage2.py after ST REPO THIRTEEN_REF
#     every manifest file is in REPO with its sha256, size and mode 644; the thirteen outputs are unchanged; EV holds
#     exactly the thirteen and the manifest's files; no link; the directories of EV are 755.
import hashlib, os, stat, sys

mode, st, repo = sys.argv[1:4]
EVP = 'docs/m2_audit_names_guard_identity_anchor_e_evidence/'
EV = os.path.join(repo, EVP)
FORBIDDEN = ('.lean', '.olean', '.ilean', '.ndjson')
problems = []


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


man = []
for i, line in enumerate(open(os.path.join(st, 'MANIFEST.txt'), encoding='utf-8').read().splitlines(), 1):
    parts = line.split('  ')
    if len(parts) != 5 or parts[3] != '<-':
        problems.append(f'manifest line {i}: unexpected form')
        continue
    man.append((parts[0], int(parts[1]), parts[2], parts[4]))
mpaths = [m[2] for m in man]
if len(set(mpaths)) != len(mpaths):
    problems.append('manifest: a path occurs twice')
for p in mpaths:
    if not p.startswith(EVP):
        problems.append('manifest path outside the evidence folder: ' + p)
    if p.endswith(FORBIDDEN):
        problems.append('forbidden suffix: ' + p)


def walk(top):
    files, dirs, links = [], [], []
    for root, ds, fs in os.walk(top, followlinks=False):
        for n in ds + fs:
            p = os.path.join(root, n)
            if os.path.islink(p):
                links.append(p)
            elif os.path.isdir(p):
                dirs.append(p)
            else:
                files.append(p)
    return files, dirs, links


if mode == 'before':
    texts, ref_out = sys.argv[4:6]
    place = os.path.join(st, 'place')
    files, dirs, links = walk(place)
    rel = sorted(os.path.relpath(p, place) for p in files)
    if set(rel) != set(mpaths) or len(rel) != len(mpaths):
        problems.append(f'tree vs manifest: {len(rel)} files, {len(mpaths)} lines; only in tree '
                        f'{sorted(set(rel) - set(mpaths))}; only in manifest {sorted(set(mpaths) - set(rel))}')
    for s, size, p, _ in man:
        f = os.path.join(place, p)
        if os.path.isfile(f) and not os.path.islink(f):
            if sha(f) != s or os.path.getsize(f) != size:
                problems.append('sha256 or size differs: ' + p)
            if stat.S_IMODE(os.lstat(f).st_mode) != 0o644:
                problems.append('mode not 644: ' + p)
    if links:
        problems.append('links: ' + ', '.join(links))
    bad_dirs = [os.path.relpath(d, place) for d in dirs if stat.S_IMODE(os.lstat(d).st_mode) != 0o755]
    if bad_dirs:
        problems.append('directories not 755: ' + ', '.join(bad_dirs))
    exist = [p for p in mpaths if os.path.lexists(os.path.join(repo, p))]
    if exist:
        problems.append('destinations that exist in REPO: ' + ', '.join(exist))
    for name, staged in (('evidence_README.md', EVP + 'README.md'), ('commit_message.txt', EVP + 'process/commit_message.txt')):
        if open(os.path.join(texts, name), 'rb').read() != open(os.path.join(place, staged), 'rb').read():
            problems.append('not byte-identical to IN5B/texts/' + name + ': ' + staged)
    ev_entries = sorted(os.listdir(EV))
    ev_files = [n for n in ev_entries if os.path.isfile(os.path.join(EV, n)) and not os.path.islink(os.path.join(EV, n))]
    if len(ev_entries) != 13 or len(ev_files) != 13:
        problems.append(f'EV holds {len(ev_entries)} entries, {len(ev_files)} regular files (13 expected)')
    with open(ref_out, 'x', encoding='utf-8') as fo:
        for n in ev_files:
            fo.write(f'{sha(os.path.join(EV, n))}  {os.path.getsize(os.path.join(EV, n))}  {n}\n')
    print(f'tree: {len(rel)} files, {len(dirs)} directories, {len(links)} links; manifest: {len(mpaths)} lines; '
          f'destinations existing in REPO: {len(exist)}; EV now: {len(ev_files)} files (reference: {ref_out.rsplit("/", 1)[-1]})')
elif mode == 'after':
    ref = sys.argv[4]
    for s, size, p, _ in man:
        f = os.path.join(repo, p)
        if not os.path.isfile(f) or os.path.islink(f):
            problems.append('missing in REPO: ' + p)
            continue
        if sha(f) != s or os.path.getsize(f) != size:
            problems.append('sha256 or size differs in REPO: ' + p)
        if stat.S_IMODE(os.lstat(f).st_mode) != 0o644:
            problems.append('mode not 644 in REPO: ' + p)
    thirteen = {}
    for line in open(ref, encoding='utf-8').read().splitlines():
        s, size, n = line.split('  ')
        thirteen[n] = (s, int(size))
    for n, (s, size) in thirteen.items():
        f = os.path.join(EV, n)
        if not os.path.isfile(f) or sha(f) != s or os.path.getsize(f) != size:
            problems.append('an output changed or is missing: ' + n)
    files, dirs, links = walk(EV)
    rel = sorted(os.path.relpath(p, EV) for p in files)
    expected = sorted(list(thirteen) + [p[len(EVP):] for p in mpaths])
    if rel != expected:
        problems.append(f'EV holds {len(rel)} files, {len(expected)} expected; extra {sorted(set(rel) - set(expected))}; '
                        f'missing {sorted(set(expected) - set(rel))}')
    if links:
        problems.append('links in EV: ' + ', '.join(links))
    bad_dirs = [os.path.relpath(d, EV) for d in dirs if stat.S_IMODE(os.lstat(d).st_mode) != 0o755]
    if bad_dirs:
        problems.append('directories of EV not 755: ' + ', '.join(bad_dirs))
    print(f'EV: {len(rel)} files ({len(thirteen)} outputs + {len(mpaths)} of the manifest expected), '
          f'{len(dirs)} directories, {len(links)} links')
else:
    problems.append('unknown mode ' + mode)
print('problems: ' + (str(len(problems)) + ' ' + '; '.join(problems) if problems else '0'))
print('RESULT: ' + ('PASS' if not problems else 'FAIL'))
sys.exit(0 if not problems else 1)
