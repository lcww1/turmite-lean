"""Phase 6b, step 4 helper (text only; starts no process): every name between backticks outside section 5 of the
report's fourth version that looks like a file or folder, resolved against (1) the session's staging listing of
Phase 6b (P6b/session_staging_listing.txt: its map, what its staging script adds, its nanoda folder), (2) the subagent's
staging map (A/stage_map_3.tsv, with the files that stage_4 adds under subagent/report/), (3) the seven milestone
files and the baseline's tracked paths OUTSIDE docs/. Names under docs/ are not resolved (rule 8 of the first brief:
no search that reaches docs/); they are printed as such. A name with a wildcard is matched as a pattern; a name
ending in / as a folder. Usage: python3 -I name_check_v3.py TEXT PASSAGES
"""
import fnmatch
import re
import sys

P6 = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_phase6b/'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/trf/'
B = '/private/tmp/claude-501/s/287161708042/scratchpad/baseline_trf/tracked.sha256'
EVP = 'docs/m2_top_right_cell_first_contact_evidence/'
NEW = ['TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean', 'scripts/plateau_top_right_cell/KernelAudit.lean',
       'scripts/plateau_top_right_cell/TheoremStatements.lean', 'scripts/plateau_top_right_cell/check_outputs.py',
       'scripts/plateau_top_right_cell/expected_theorem_statements.txt',
       'scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh']
STAGE3_ADDS = ['build_text_v4.py', 'build_text_v4_output.txt', 'main_text_template_8.md', 'claims_v4.txt',
               'changes_v3_to_v4.txt', 'mechanical_check_v4_output.txt', 'name_check_v4.py', 'name_check_v4_output.txt',
               'reading_of_session_texts_v3.txt']

text_path, passages_path = sys.argv[1:3]
text = open(text_path, encoding='utf-8').read()
s5 = open(passages_path, encoding='utf-8').read()
assert text.count(s5) == 1
start = text.index(s5)
first = text[:start].count('\n') + 1
last = first + s5.count('\n') - 1

session, part = set(), 0
for ln in open(P6 + 'session_staging_listing.txt', encoding='utf-8'):
    ln = ln.rstrip('\n')
    if ln.startswith('Part 1'):
        part = 1
    elif ln.startswith('Part 2'):
        part = 2
    elif ln.startswith('Part 3'):
        part = 3
    elif ln and part and not ln.startswith('("not written'):
        name = ln.split('\t')[0]
        if part == 2 and name.startswith('every file'):
            continue
        session.add(name[len(EVP):] if name.startswith(EVP) else name)
mine = {ln.split('\t')[0][len(EVP):] for ln in open(A + 'stage_map_3.tsv', encoding='utf-8')}
mine |= {'subagent/report/' + n for n in STAGE3_ADDS}
repo = set(NEW)
for ln in open(B, encoding='utf-8'):
    p = ln.rstrip('\n').split('  ', 1)[1]
    if not p.startswith('docs/'):
        repo.add(p)
ev = session | mine


def folders(paths):
    out = set()
    for p in paths:
        parts = p.split('/')
        for k in range(1, len(parts)):
            out.add('/'.join(parts[:k]) + '/')
    return out


ev_dirs, repo_dirs = folders(ev), folders(repo)
PATHLIKE = re.compile(r'^[^\s`]*(/|\.(txt|md|py|json|tsv|sha256|lean|sh|toml))$')


def resolve(t):
    if t.startswith('docs/') and not t.startswith(EVP):
        return 'UNDER docs/: not resolved (rule 8)'
    c = t[len(EVP):] if t.startswith(EVP) else t
    if c == '':
        return 'the evidence folder itself'
    if '*' in c or '<' in c:
        pat = re.sub(r'<[^>]*>', '*', c)
        hits = sorted(p for p in ev | repo if fnmatch.fnmatch(p, pat))
        return 'pattern, %d match(es), e.g. %s' % (len(hits), hits[0]) if hits else 'NOT FOUND (pattern)'
    if c in session or c in ev_dirs and any(p.startswith(c) for p in session):
        return 'evidence, session listing: ' + c
    if c in mine or c in ev_dirs:
        return 'evidence, subagent map (stage_3 or the files stage_4 adds): ' + c
    if c in repo or c in repo_dirs:
        return 'repository (outside docs/): ' + c
    ends = sorted(p for p in ev if p.endswith('/' + c))
    if ends:
        return 'evidence, only as the last part of %d path(s), e.g. %s' % (len(ends), ends[0])
    return 'NOT FOUND'


seen = set()
for no, line in enumerate(text.split('\n'), 1):
    if first <= no <= last:
        continue
    for token in re.findall(r'`([^`]+)`', line):
        if not PATHLIKE.match(token) or token in seen:
            continue
        seen.add(token)
        print('%4d  %-62s %s' % (no, token, resolve(token)))
print('section 5 spans lines %d-%d (left out); %d distinct names checked' % (first, last, len(seen)))
