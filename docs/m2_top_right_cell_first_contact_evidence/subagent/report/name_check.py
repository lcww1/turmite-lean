"""Phase 5, Task B helper (text only; starts no process): every name between backticks in the session's four texts
that looks like a file or folder, resolved against the session's staging listing and the subagent's staging map.
Repository paths outside the evidence folder are printed for a separate existence check (git cat-file -e at the
baseline, or the new files of the milestone). Usage: python3 -I name_check.py
"""
import fnmatch
import re

P5 = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_phase5/'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/trf/'
EVP = 'docs/m2_top_right_cell_first_contact_evidence/'
TEXTS = ['evidence_README_v1.md', 'nanoda_README.md', 'commit_message_v1.txt', 'replacement_passages.md']

listing, nanoda = set(), set()
for ln in open(P5 + 'session_staging_listing.txt', encoding='utf-8'):
    ln = ln.rstrip('\n')
    if not ln or ln.startswith('#'):
        continue
    if '\t' in ln:
        listing.add(ln.split('\t')[0])
    else:
        nanoda.add(ln)
mine = set()
for ln in open(A + 'stage_map_1.tsv', encoding='utf-8'):
    dest = ln.split('\t')[0]
    assert dest.startswith(EVP)
    mine.add(dest[len(EVP):])
# Files that the subagent's second staging tree adds (Task C of the Phase 5 brief), and the report itself.
mine_planned = {'subagent/report/'}
ev_all = listing | nanoda | mine
ev_dirs = {p.rsplit('/', 1)[0] + '/' for p in ev_all if '/' in p}
# every ancestor folder
for p in list(ev_dirs):
    parts = p.rstrip('/').split('/')
    for k in range(1, len(parts)):
        ev_dirs.add('/'.join(parts[:k]) + '/')

PATHLIKE = re.compile(r'^[^\s`]*(/|\.(txt|md|py|json|tsv|sha256|lean|sh|jsonl))[^\s`]*$')
REPO_PREFIX = ('docs/', 'scripts/plateau_', 'scripts/verify_parity.sh', 'TurmiteLean/', 'lakefile', 'lean-toolchain')


def resolve(token, text):
    t = token.strip()
    cands = []
    if text == 'nanoda_README.md':
        if t.startswith('../'):
            cands.append(t[3:])
        elif not t.startswith(REPO_PREFIX):
            cands.append('nanoda/' + t)
            if '/' not in t:
                cands.append('nanoda/scripts/' + t)
    if t.startswith(EVP):
        cands.append(t[len(EVP):])
    cands.append(t)
    for c in cands:
        if '*' in c:
            hits = [p for p in ev_all if fnmatch.fnmatch(p, c)]
            if hits:
                return 'FOUND (pattern: %d files, e.g. %s)' % (len(hits), sorted(hits)[0])
            continue
        if c in listing:
            return 'FOUND in the session listing: ' + c
        if c in nanoda:
            return 'FOUND in the session nanoda listing: ' + c
        if c in mine:
            return 'FOUND in the subagent staging map: ' + c
        if c in ev_dirs or c + '/' in ev_dirs:
            return 'FOUND as a folder of the evidence maps: ' + c
        if c in mine_planned:
            return 'PLANNED in the subagent second staging tree: ' + c
    if t.startswith(REPO_PREFIX):
        return 'REPOSITORY PATH (check separately)'
    return 'NOT FOUND in either map'


for text in TEXTS:
    body = open(P5 + text, encoding='utf-8').read()
    print('=' * 20, text)
    seen = set()
    for no, line in enumerate(body.split('\n'), 1):
        for token in re.findall(r'`([^`]+)`', line):
            if not PATHLIKE.match(token) or token in seen:
                continue
            seen.add(token)
            print('%4d  %-75s %s' % (no, token, resolve(token, text)))
    if text == 'commit_message_v1.txt':
        # the commit message sets no backticks: list its path-like words too
        for no, line in enumerate(body.split('\n'), 1):
            for token in re.findall(r'[A-Za-z0-9_./-]+', line):
                if '/' in token and token not in seen and not token.startswith('http'):
                    seen.add(token)
                    print('%4d  %-75s %s' % (no, token.rstrip('.,;:'), resolve(token.rstrip('.,;:'), text)))
