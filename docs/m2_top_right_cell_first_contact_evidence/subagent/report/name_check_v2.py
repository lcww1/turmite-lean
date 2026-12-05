"""Phase 5, step 3 helper (text only; starts no process): every name between backticks outside section 5 of the
report's second version that looks like a file or folder, resolved against (1) the session's staging listing
(P5/session_staging_listing.txt, a snapshot), (2) the subagent's staging map of stage_1 (A/stage_map_1.tsv), (3) the
baseline's tracked files (B/tracked.sha256, paths only) and the seven files of the milestone in the repository.
A name with a wildcard is matched as a pattern; a name ending in / as a folder. Usage:
python3 -I name_check_v2.py TEXT PASSAGES
"""
import fnmatch
import re
import sys

P5 = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_phase5/'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/trf/'
B = '/private/tmp/claude-501/s/287161708042/scratchpad/baseline_trf/tracked.sha256'
EVP = 'docs/m2_top_right_cell_first_contact_evidence/'
NEW = ['TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean', 'scripts/plateau_top_right_cell/KernelAudit.lean',
       'scripts/plateau_top_right_cell/TheoremStatements.lean', 'scripts/plateau_top_right_cell/check_outputs.py',
       'scripts/plateau_top_right_cell/expected_theorem_statements.txt',
       'scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh',
       'docs/m2_top_right_cell_first_contact_instruction_verbatim.md']

text_path, passages_path = sys.argv[1:3]
text = open(text_path, encoding='utf-8').read()
s5 = open(passages_path, encoding='utf-8').read()
assert text.count(s5) == 1
start = text.index(s5)
first = text[:start].count('\n') + 1
last = first + s5.count('\n') - 1

listing = set()
for ln in open(P5 + 'session_staging_listing.txt', encoding='utf-8'):
    ln = ln.rstrip('\n')
    if ln and not ln.startswith('#'):
        listing.add(ln.split('\t')[0] if '\t' in ln else ln)
mine = set()
for ln in open(A + 'stage_map_1.tsv', encoding='utf-8'):
    mine.add(ln.split('\t')[0][len(EVP):])
tracked = set()
for ln in open(B, encoding='utf-8'):
    tracked.add(ln.rstrip('\n').split('  ', 1)[1])
repo = tracked | set(NEW)
ev = listing | mine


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
    hits = []
    for name, pool, dirs in (('session listing or stage_1 map (evidence folder)', ev, ev_dirs),
                             ('repository (baseline tracked or milestone file)', repo, repo_dirs)):
        cands = [t, t[len(EVP):]] if t.startswith(EVP) else [t]
        for c in cands:
            if '*' in c or '<' in c:
                pat = re.sub(r'<[^>]*>', '*', c)
                n = [p for p in pool if fnmatch.fnmatch(p, pat)] + [d for d in dirs if fnmatch.fnmatch(d, pat)]
                if n:
                    hits.append('%s: pattern, %d match(es), e.g. %s' % (name, len(n), sorted(n)[0]))
            elif c in pool or c in dirs:
                hits.append(name + ': ' + c)
            else:
                ends = sorted(p for p in pool if p.endswith('/' + c))
                if ends:
                    hits.append('%s: as the last part of %d path(s), e.g. %s' % (name, len(ends), ends[0]))
    return '; '.join(hits) if hits else 'NOT FOUND'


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
