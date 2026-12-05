"""Phase 6, Task B helper (text only; starts no process): every name between backticks in the session's four texts
(second versions) that looks like a file or folder, and every path-like word of the commit message, resolved against
the session's staging listing of Phase 6 (P6/session_staging_listing.txt: part 1 the session's map, part 2 what its
staging script adds, part 3 its nanoda folder) and the subagent's staging map (A/stage_map_2.tsv, with the files
that stage_3 adds under subagent/report/). Repository names outside docs/ are resolved against the seven milestone
files and the baseline's tracked paths outside docs/; names under docs/ are NOT resolved (rule 8 of the first brief)
and are printed as such. Usage: python3 -I name_check_p6.py
"""
import fnmatch
import re

P6 = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_phase6/'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/trf/'
B = '/private/tmp/claude-501/s/287161708042/scratchpad/baseline_trf/tracked.sha256'
EVP = 'docs/m2_top_right_cell_first_contact_evidence/'
TEXTS = ['evidence_README_v2.md', 'nanoda_README_v2.md', 'commit_message_v2.txt', 'replacement_passages.md']
NEW = ['TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean', 'scripts/plateau_top_right_cell/KernelAudit.lean',
       'scripts/plateau_top_right_cell/TheoremStatements.lean', 'scripts/plateau_top_right_cell/check_outputs.py',
       'scripts/plateau_top_right_cell/expected_theorem_statements.txt',
       'scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh',
       'docs/m2_top_right_cell_first_contact_instruction_verbatim.md', 'docs/m2_top_right_cell_first_contact_report.md']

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
        first = ln.split('\t')[0]
        if part == 2 and first.startswith('every file'):
            continue
        if first.startswith(EVP):
            first = first[len(EVP):]
        session.add(first)
mine = set()
for ln in open(A + 'stage_map_2.tsv', encoding='utf-8'):
    mine.add(ln.split('\t')[0][len(EVP):])
mine |= {'subagent/report/' + n for n in ('reading_of_session_texts_v2.txt', 'claims_v3.txt', 'changes_v2_to_v3.txt')}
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
PATHLIKE = re.compile(r'^[^\s`]*(/|\.(txt|md|py|json|jsonl|tsv|sha256|lean|sh|toml))$')


def resolve(token, text):
    t = token.strip().rstrip('.,;:)')
    cands = []
    if text == 'nanoda_README_v2.md':
        if t.startswith('../'):
            cands.append(t[3:])
        elif not t.startswith(('docs/', 'scripts/plateau_', 'TurmiteLean/', '…')):
            cands.append('nanoda/' + t)
    if t.startswith(EVP):
        cands.append(t[len(EVP):])
    cands.append(t)
    for c in cands:
        if '*' in c or '<' in c:
            pat = re.sub(r'<[^>]*>', '*', c)
            hits = sorted([p for p in ev if fnmatch.fnmatch(p, pat)] + [d for d in ev_dirs if fnmatch.fnmatch(d, pat)])
            if hits:
                return 'evidence: pattern, %d match(es), e.g. %s' % (len(hits), hits[0])
            hits = sorted(p for p in repo if fnmatch.fnmatch(p, pat))
            if hits:
                return 'repository (outside docs/): pattern, %d match(es), e.g. %s' % (len(hits), hits[0])
            continue
        if c in session or c in ev_dirs and any(p.startswith(c) for p in session):
            return 'evidence: in the session listing: ' + c
        if c in mine or c in ev_dirs:
            return 'evidence: in the subagent map (stage_2 or the files stage_3 adds): ' + c
        if c in repo or c in repo_dirs:
            return 'repository (outside docs/): ' + c
    if t.startswith('docs/'):
        return 'UNDER docs/: not resolved (rule 8)'
    ends = sorted(p for p in ev if p.endswith('/' + t))
    if ends:
        return 'evidence: only as the last part of %d path(s), e.g. %s' % (len(ends), ends[0])
    return 'NOT FOUND'


for text in TEXTS:
    body = open(P6 + text, encoding='utf-8').read()
    print('=' * 20, text)
    seen = set()
    for no, line in enumerate(body.split('\n'), 1):
        tokens = re.findall(r'`([^`]+)`', line)
        if text == 'commit_message_v2.txt':
            tokens += [w for w in re.findall(r'[A-Za-z0-9_./*<>-]+', line) if '/' in w]
        for token in tokens:
            if not PATHLIKE.match(token.rstrip('.,;:)')) or token in seen:
                continue
            seen.add(token)
            print('%4d  %-72s %s' % (no, token, resolve(token, text)))
