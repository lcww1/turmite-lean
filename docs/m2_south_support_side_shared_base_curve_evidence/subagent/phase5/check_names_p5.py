"""check_names_p5.py — Phase 5, task B: every file or folder name between backticks in the session's four texts,
against the session's staging listing, the subagent's staging map and the repository. Subagent scratch tool.

Usage: python3 -I check_names_p5.py

Text processing only; it starts no process and writes no file: it prints one line per name that it cannot place
(and a count of the names it places), so that its output is shown, not stored. Repository paths are tested by
os.path.exists on the named path only (no listing). Known names:
  - the session's listing, part 1 (destinations under the evidence folder) and part 2 (names under nanoda/), and the
    kinds of names that its head says are added at the placement (patterns);
  - the subagent's staging map stage_map_1.tsv (destinations, made relative to the evidence folder) and the folders
    subagent/report/ and subagent/phase5/ of Task C;
  - files of the repository.
A name in nanoda_README.md is resolved against nanoda/ first (with ../ against the evidence folder).
"""
import fnmatch
import os
import re

REPO = '/Users/liamwelsh/Claude/turmite-lean'
P5 = '/private/tmp/claude-501/s/287161708042/scratchpad/ssc_inputs_phase5'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/ssc'
EV = 'docs/m2_south_support_side_shared_base_curve_evidence'
TEXTS = ['evidence_README_v1.md', 'nanoda_README.md', 'commit_message_v1.txt', 'session_figures_addendum_1.txt']

known = set()
lines = open(P5 + '/session_staging_listing.txt', encoding='utf-8').read().split('\n')
part = 0
for ln in lines:
    if ln.startswith('Part 1'):
        part = 1
        continue
    if ln.startswith('Part 2'):
        part = 2
        continue
    if part == 1 and '\t' in ln:
        known.add(ln.split('\t')[0])
    elif part == 2 and ln.strip() and not ln.startswith(' '):
        known.add('nanoda/' + ln.strip())
added_patterns = ['orchestrator_checks/check_after_phase*_output.txt', 'orchestrator_checks/main_text_check_output_v*.txt',
                  'orchestrator_checks/check_subagent_stage_*_output.txt', 'orchestrator_checks/extra_*',
                  'process/briefs/*', 'process/subagent_handback_phase*.txt', 'process/subagent_staging/*',
                  'MANIFEST.sha256']
for ln in open(A + '/stage_map_1.tsv', encoding='utf-8').read().split('\n'):
    if ln:
        rel = ln.split('\t')[0]
        if rel.startswith(EV + '/'):
            known.add(rel[len(EV) + 1:])
task_c = ['subagent/report/*', 'subagent/phase5/*']
# the fourteen outputs already in the evidence folder (a listing of that one folder, names only)
for n in os.listdir(REPO + '/' + EV):
    known.add(n)
everything = sorted(known) + added_patterns + task_c


def by_basename(name):
    # a bare name (no folder) as the texts write it inside a list headed by its folder
    if name.endswith('/'):
        hits = [k for k in everything if ('/' + name) in ('/' + k)]
    else:
        hits = [k for k in everything if fnmatch.fnmatch(os.path.basename(k), name)
                or fnmatch.fnmatch(name, os.path.basename(k))]
    return hits


def is_known(name):
    if '/' not in name.rstrip('/'):
        hits = by_basename(name)
        if hits:
            return 'by its bare name: ' + ', '.join(hits[:2])
    n = name.rstrip('/')
    if name.endswith('/'):
        if any(k.startswith(n + '/') for k in known):
            return 'a folder of the maps'
        if any(p.startswith(n + '/') for p in added_patterns + task_c):
            return 'a folder named in the listing head or in Task C'
        return None
    if n in known:
        return 'in the maps'
    if '*' in n or '?' in n:
        if any(fnmatch.fnmatch(k, n) for k in known):
            return 'pattern matching names of the maps'
    for p in added_patterns + task_c:
        if fnmatch.fnmatch(n, p):
            return 'added at the placement (listing head) or Task C'
    return None


def repo_exists(name):
    p = os.path.normpath(os.path.join(REPO, name.rstrip('/')))
    if not p.startswith(REPO + '/'):
        return False
    return os.path.exists(p)


PATHY = re.compile(r'(/|\.(txt|md|py|lean|sh|json|tsv|sha256|jsonl)$)')
total = placed = 0
for t in TEXTS:
    text = open(P5 + '/' + t, encoding='utf-8').read()
    for m in re.finditer(r'`([^`\n]+)`', text):
        tok = m.group(1)
        line_no = text.count('\n', 0, m.start()) + 1
        parts = tok.split() if ' ' in tok else [tok]
        for part in parts:
            part = part.split('=', 1)[1] if part.startswith('EVIDENCE=') else part
            part = part.rstrip('.,;:')
            if not PATHY.search(part) or part.startswith('<') or part.startswith('…') or '<' in part:
                continue
            total += 1
            cands = []
            if t == 'nanoda_README.md':
                if part.startswith('../'):
                    cands.append(os.path.normpath(part[3:]))
                else:
                    cands.append('nanoda/' + part)
            if part.startswith(EV + '/'):
                cands.append(part[len(EV) + 1:])
            cands.append(part)
            where = None
            for c in cands:
                where = is_known(c)
                if where:
                    break
            if not where:
                for c in [part] + cands:
                    if repo_exists(c):
                        where = 'a repository path'
                        break
            if where:
                placed += 1
            else:
                print('NOT PLACED: %s line %d: %s' % (t, line_no, part))
print('names tested: %d; placed: %d; not placed: %d' % (total, placed, total - placed))
