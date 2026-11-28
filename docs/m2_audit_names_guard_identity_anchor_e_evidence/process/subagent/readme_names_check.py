# readme_names_check.py -- Phase 5, step 1: every name in backticks in the session's README (third version), resolved
# against the session's manifest (ST/MANIFEST.txt), the subagent's planned tree (its Phase 3 map A/last_map.tsv plus the
# files this phase adds), the files now in EV and the repository's own paths. Reads only; prints its result.
# Usage: python3 -I readme_names_check.py README MANIFEST LAST_MAP EV_DIR REPO
import os, re, sys

readme, manifest, last_map, ev_dir, repo = sys.argv[1:6]
EVP = 'docs/m2_audit_names_guard_identity_anchor_e_evidence/'
text = open(readme, encoding='utf-8').read()
names = [(text.count('\n', 0, m.start()) + 1, m.group(1)) for m in re.finditer(r'`([^`\n]+)`', text)]

sess = [l.split('  ')[2] for l in open(manifest, encoding='utf-8').read().splitlines() if l.strip()]
mine = [l.split('\t')[0] for l in open(last_map, encoding='utf-8').read().splitlines() if l.strip()]
added = [EVP + p for p in ('process/review_of_session_texts_pass2.txt', 'process/check_of_session_texts_v3.txt',
                           'process/failures_and_reruns.txt', 'process/failures_and_reruns_gen_v2.py',
                           'evidence_inventory.txt')]
ev_now = [EVP + n for n in sorted(os.listdir(ev_dir))]
allp = sess + mine + added + ev_now
rel = sorted({p[len(EVP):] for p in allp if p.startswith(EVP)})
dirs = set()
for p in rel:
    parts = p.split('/')
    for i in range(1, len(parts)):
        dirs.add('/'.join(parts[:i]) + '/')
base = {}
for p in rel:
    base.setdefault(p.rsplit('/', 1)[-1], []).append(p)

NOT_FILES = {'lean', 'lake', 'hdiutil', 'install', 'git add', 'git commit', 'verify_parity: PASS',
             '«review anchor»', 'PaperReview.ordinaryName'}
unresolved = []
for line, n in names:
    if n in rel:
        how = 'a file of EV'
    elif n.endswith('/') and n in dirs:
        how = 'a folder of EV'
    elif n.startswith('…') and any(p.endswith(n[1:]) for p in rel):
        how = 'a pattern of EV files (' + str(sum(1 for p in rel if p.endswith(n[1:]))) + ')'
    elif n in allp:
        how = 'a path of the planned trees (outside EV)'
    elif n.startswith(('docs/', 'scripts/', '.lake/')) and os.path.exists(os.path.join(repo, n)):
        how = 'a path of the repository'
    elif n in base:
        how = 'the name of ' + ', '.join(base[n])
    elif n in NOT_FILES or re.fullmatch(r'[0-9a-f]{8,40}', n) or n.startswith('lean/m2-') or re.fullmatch(r'\.[a-z]+', n):
        how = 'not a file name'
    else:
        how = 'UNRESOLVED'
        unresolved.append((line, n))
    print(f'line {line:3d}  {n}  ->  {how}')
print(f'names in backticks: {len(names)}; unresolved: {len(unresolved)} {unresolved}')
