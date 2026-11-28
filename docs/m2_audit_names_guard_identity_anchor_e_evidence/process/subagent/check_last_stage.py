# check_last_stage.py -- Phase 5 second part, step 4: the subagent's staging tree A/last_stage BEFORE its placement and
# its files in the repository AFTER. Reads only; prints its result.
#   before: python3 -I check_last_stage.py before SP REPO SESSION_MANIFEST THIRTEEN_REF README
#     every file under A/last_stage/place against its manifest line (sha256, size) and its source (byte for byte); the
#     manifest lists exactly those files and exactly the paths of the final map; files 644, directories 755; no link; no
#     forbidden suffix; no path outside the report file and the evidence folder; no path of the session's manifest;
#     none of the thirteen outputs; no destination exists in REPO; the subagent's files in the top level and in
#     process/ itself are exactly those that the README names there; every name in backticks in the README (the placed
#     README.md) resolves, and the names it gives for the subagent's files are files or folders of this tree.
#   after:  python3 -I check_last_stage.py after SP REPO SESSION_MANIFEST THIRTEEN_REF
#     every manifest file is in REPO with its sha256, size and mode 644; EV holds exactly the thirteen outputs, the
#     session's files and the subagent's (each unchanged); no link; the directories of EV are 755.
import hashlib, os, re, stat, sys

mode, SP, repo, sman, ref13 = sys.argv[1:6]
A = SP + '/nfa'
EVP = 'docs/m2_audit_names_guard_identity_anchor_e_evidence/'
RPT = 'docs/m2_audit_names_guard_identity_anchor_e_report.md'
EV = os.path.join(repo, EVP)
FORBIDDEN = ('.lean', '.olean', '.ilean', '.ndjson')
problems = []


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def walk(top):
    files, dirs, links = [], [], []
    for root, ds, fs in os.walk(top, followlinks=False):
        for n in ds + fs:
            p = os.path.join(root, n)
            (links if os.path.islink(p) else dirs if os.path.isdir(p) else files).append(p)
    return files, dirs, links


man = []
for i, line in enumerate(open(A + '/last_stage/MANIFEST.txt', encoding='utf-8').read().splitlines(), 1):
    parts = line.split('  ')
    if len(parts) != 5 or parts[3] != '<-' or not parts[4].startswith('SP/'):
        problems.append(f'manifest line {i}: unexpected form')
        continue
    man.append((parts[0], int(parts[1]), parts[2], parts[4][3:]))
mpaths = [m[2] for m in man]
sess = {}
for l in open(sman, encoding='utf-8').read().splitlines():
    if l.strip():
        q = l.split('  ')
        sess[q[2]] = (q[0], int(q[1]))
thirteen = {}
for l in open(ref13, encoding='utf-8').read().splitlines():
    if l.strip():
        q = l.split('  ')
        thirteen[EVP + q[2]] = (q[0], int(q[1]))

if mode == 'before':
    readme = sys.argv[6]
    place = A + '/last_stage/place'
    mapl = [l.split('\t') for l in open(A + '/last_map_final.tsv', encoding='utf-8').read().splitlines() if l.strip()]
    mapsrc = dict((p, s) for p, s in mapl)
    files, dirs, links = walk(place)
    rel = sorted(os.path.relpath(p, place) for p in files)
    if not (set(rel) == set(mpaths) == set(mapsrc)) or not (len(rel) == len(mpaths) == len(mapl)):
        problems.append(f'tree {len(rel)}, manifest {len(mpaths)}, map {len(mapl)} differ')
    for s, size, p, source in man:
        f = os.path.join(place, p)
        if not os.path.isfile(f) or os.path.islink(f):
            problems.append('not a regular file in the tree: ' + p)
            continue
        data = open(f, 'rb').read()
        if hashlib.sha256(data).hexdigest() != s or len(data) != size:
            problems.append('sha256 or size differs from the manifest: ' + p)
        if source != mapsrc.get(p) or data != open(os.path.join(SP, source), 'rb').read():
            problems.append('differs from its source: ' + p)
        if stat.S_IMODE(os.lstat(f).st_mode) != 0o644:
            problems.append('mode not 644: ' + p)
        if p.endswith(FORBIDDEN):
            problems.append('forbidden suffix: ' + p)
        if p != RPT and not p.startswith(EVP):
            problems.append('outside the report file and the evidence folder: ' + p)
        if p in sess:
            problems.append('a path of the session manifest: ' + p)
        if p in thirteen:
            problems.append('one of the thirteen outputs: ' + p)
        if os.path.lexists(os.path.join(repo, p)):
            problems.append('destination exists in REPO: ' + p)
    if links:
        problems.append('links: ' + ', '.join(links))
    bad = [os.path.relpath(d, place) for d in dirs + [place] if stat.S_IMODE(os.lstat(d).st_mode) != 0o755]
    if bad:
        problems.append('directories not 755: ' + ', '.join(bad))
    mine_ev = [p[len(EVP):] for p in mpaths if p.startswith(EVP)]
    top = sorted(p for p in mine_ev if '/' not in p)
    proc = sorted(p[len('process/'):] for p in mine_ev if p.startswith('process/') and p.count('/') == 1)
    want_top = sorted(['verify_parity_output.txt', 'verifier_diff.txt', 'after_run_checks.py', 'after_run_checks_output.txt'])
    want_proc = sorted(['review_of_session_texts_pass1.txt', 'review_of_session_texts_pass2.txt',
                        'check_of_session_texts_v3.txt', 'check_of_session_texts_v4.txt', 'failures_and_reruns.txt',
                        'failures_and_reruns_gen.py', 'failures_and_reruns_gen_v2.py'])
    if top != want_top:
        problems.append(f'the subagent\'s top-level files {top} are not those the README names {want_top}')
    if proc != want_proc:
        problems.append(f'the subagent\'s files in process/ itself {proc} are not those the README names {want_proc}')
    text = open(readme, encoding='utf-8').read()
    ticks = set(re.findall(r'`([^`\n]+)`', text))
    brief_names = ['regression/', 'report_edit/', 'review_of_session_texts_pass1.txt', 'review_of_session_texts_pass2.txt',
                   'check_of_session_texts_v3.txt', 'check_of_session_texts_v4.txt', 'failures_and_reruns.txt',
                   'process/subagent/', 'process/text_versions/', 'verify_parity_output.txt', 'verifier_diff.txt',
                   'after_run_checks.py', 'after_run_checks_output.txt']
    mine_dirs = {'/'.join(p.split('/')[:i]) + '/' for p in mine_ev for i in range(1, p.count('/') + 1)}
    mine_base = {p.rsplit('/', 1)[-1] for p in mine_ev}
    for n in brief_names:
        if n not in ticks:
            problems.append('the README does not name ' + n)
        if not (n in mine_dirs or n in mine_base or n in mine_ev):
            problems.append('not a file or folder of the tree: ' + n)
    allrel = set(mine_ev) | {p[len(EVP):] for p in sess} | {p[len(EVP):] for p in thirteen} | {'evidence_inventory.txt'}
    alldirs = {'/'.join(p.split('/')[:i]) + '/' for p in allrel for i in range(1, p.count('/') + 1)}
    dirbase = {d.rstrip('/').rsplit('/', 1)[-1] + '/' for d in alldirs}
    allbase = {p.rsplit('/', 1)[-1] for p in allrel}
    unresolved = []
    for n in sorted(ticks):
        if n in allrel or n in alldirs or n in dirbase or n in allbase:
            continue
        if n.startswith('…') and any(p.endswith(n[1:]) for p in allrel):
            continue
        if n.startswith(('docs/', 'scripts/', '.lake/')) and (os.path.exists(os.path.join(repo, n)) or n == RPT):
            continue
        if re.fullmatch(r'[0-9a-f]{8,40}|\.[a-z]+|lean/m2-.*', n) or n in {'lean', 'lake', 'hdiutil', 'install', 'git add',
                                                                          'git commit', 'verify_parity: PASS',
                                                                          '«review anchor»', 'PaperReview.ordinaryName'}:
            continue
        unresolved.append(n)
    if unresolved:
        problems.append('README names that resolve nowhere: ' + ', '.join(unresolved))
    print(f'tree: {len(rel)} files ({len(mine_ev)} in the evidence folder, the report file outside), {len(dirs) + 1} '
          f'directories, {len(links)} links; manifest {len(mpaths)} lines; final map {len(mapl)} lines; README names '
          f'in backticks: {len(ticks)} distinct, unresolved {len(unresolved)}')
elif mode == 'after':
    for s, size, p, _ in man:
        f = os.path.join(repo, p)
        if not os.path.isfile(f) or os.path.islink(f):
            problems.append('missing in REPO: ' + p)
            continue
        if sha(f) != s or os.path.getsize(f) != size:
            problems.append('sha256 or size differs in REPO: ' + p)
        if stat.S_IMODE(os.lstat(f).st_mode) != 0o644:
            problems.append('mode not 644 in REPO: ' + p)
    files, dirs, links = walk(EV)
    rel = sorted(EVP + os.path.relpath(p, EV) for p in files)
    expected = sorted(list(thirteen) + list(sess) + [p for p in mpaths if p.startswith(EVP)])
    if rel != expected:
        problems.append(f'EV holds {len(rel)} files, {len(expected)} expected; extra {sorted(set(rel) - set(expected))}; '
                        f'missing {sorted(set(expected) - set(rel))}')
    for p, (s, size) in list(thirteen.items()) + list(sess.items()):
        f = os.path.join(repo, p)
        if not os.path.isfile(f) or sha(f) != s or os.path.getsize(f) != size:
            problems.append('changed or missing: ' + p)
    if links:
        problems.append('links in EV: ' + ', '.join(links))
    bad = [os.path.relpath(d, EV) for d in dirs if stat.S_IMODE(os.lstat(d).st_mode) != 0o755]
    if bad:
        problems.append('directories of EV not 755: ' + ', '.join(bad))
    print(f'REPO: {len(man)} files of the subagent\'s manifest checked; EV: {len(rel)} files ({len(thirteen)} outputs + '
          f'{len(sess)} of the session + {len([p for p in mpaths if p.startswith(EVP)])} of the subagent expected), '
          f'{len(dirs)} directories, {len(links)} links')
else:
    problems.append('unknown mode ' + mode)
print('problems: ' + (str(len(problems)) + ' ' + '; '.join(problems) if problems else '0'))
print('RESULT: ' + ('PASS' if not problems else 'FAIL'))
sys.exit(0 if not problems else 1)
