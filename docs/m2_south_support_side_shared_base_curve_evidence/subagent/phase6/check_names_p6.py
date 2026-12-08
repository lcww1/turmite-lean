"""check_names_p6.py — Phase 6, task B: every file or folder name between backticks in the session's README and
commit message (second versions), against the session's second staging listing (its parts 1, 2 and 3), the
subagent's staging map of stage_2 and the repository. Subagent scratch tool; the Phase 5 check_names_p5.py adapted.

Usage: python3 -I check_names_p6.py OUTPUT

Text processing only; it starts no process. It prints one line per name that it cannot place, one line per name
pattern with the names that the pattern matches, and a count; the same lines go to OUTPUT (exclusive creation).
Repository paths are tested by os.path.exists on the named path only (no listing). Known names:
  - the session's listing: part 1 (destinations under the evidence folder), part 2 (names under nanoda/) and part 3
    (what the session's staging script provides beyond the map: the names it gives, and its name patterns, taken
    for Phase 6: briefs/phase6/, handback_phase6, check_after_phase6, check_subagent_stage_3, main_text_check v1, v2);
  - the subagent's staging map stage_map_2.tsv (destinations, made relative to the evidence folder) and the folders
    subagent/report/ and subagent/phase6/ of Task C;
  - the fourteen files already in the evidence folder (a listing of that one folder, names only);
  - files of the repository.
"""
import fnmatch
import os
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
P6 = '/private/tmp/claude-501/s/287161708042/scratchpad/ssc_inputs_phase6'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/ssc'
EV = 'docs/m2_south_support_side_shared_base_curve_evidence'
REPORT = 'docs/m2_south_support_side_shared_base_curve_report.md'
TEXTS = ['evidence_README_v2.md', 'commit_message_v2.txt']

if len(sys.argv) != 2:
    sys.exit('usage: check_names_p6.py OUTPUT')
out = []


def say(s):
    print(s)
    out.append(s)


known = set()
lines = open(P6 + '/session_staging_listing.txt', encoding='utf-8').read().split('\n')
part = 0
for ln in lines:
    if ln.startswith('Part 1'):
        part = 1
        continue
    if ln.startswith('Part 2'):
        part = 2
        continue
    if ln.startswith('Part 3'):
        part = 3
        continue
    if part == 1 and '\t' in ln:
        known.add(ln.split('\t')[0])
    elif part == 2 and ln.strip() and not ln.startswith(' '):
        known.add('nanoda/' + ln.strip())
# part 3 of the listing (its lines 213 to 222), for Phase 6
part3_names = ['MANIFEST.sha256', 'process/subagent_staging/left_out.txt', 'process/subagent_staging/MANIFEST.txt',
               'process/subagent_staging/stage_map.tsv', 'process/subagent_handback_phase6.txt',
               'orchestrator_checks/check_after_phase6_output.txt',
               'orchestrator_checks/check_subagent_stage_3_output.txt',
               'orchestrator_checks/main_text_check_output_v1.txt', 'orchestrator_checks/main_text_check_output_v2.txt']
known.update(part3_names)
part3_patterns = ['process/briefs/phase6/*', 'process/subagent_staging/*']
for ln in open(A + '/stage_map_2.tsv', encoding='utf-8').read().split('\n'):
    if ln:
        rel = ln.split('\t')[0]
        if rel.startswith(EV + '/'):
            known.add(rel[len(EV) + 1:])
task_c = ['subagent/report/*', 'subagent/phase6/*']
# the fourteen outputs already in the evidence folder (a listing of that one folder, names only)
for n in os.listdir(REPO + '/' + EV):
    known.add(n)
everything = sorted(known) + part3_patterns + task_c


def by_basename(name):
    # a bare name (no folder) as the texts write it inside a list headed by its folder
    if name.endswith('/'):
        hits = [k for k in everything if ('/' + name) in ('/' + k)]
    else:
        hits = [k for k in everything if fnmatch.fnmatch(os.path.basename(k), name)
                or fnmatch.fnmatch(name, os.path.basename(k))]
    return hits


def is_known(name):
    if name == REPORT:
        return 'part 3 of the listing (the report)'
    if '/' not in name.rstrip('/'):
        hits = by_basename(name)
        if hits:
            return 'by its bare name: ' + ', '.join(hits[:2])
    n = name.rstrip('/')
    if name.endswith('/'):
        if any(k.startswith(n + '/') for k in known):
            return 'a folder of the maps'
        if any(p.startswith(n + '/') for p in part3_patterns + task_c):
            return 'a folder named in part 3 of the listing or in Task C'
        return None
    if n in known:
        return 'in the maps'
    if '*' in n or '?' in n:
        if any(fnmatch.fnmatch(k, n) for k in known):
            return 'pattern matching names of the maps'
    for p in part3_patterns + task_c:
        if fnmatch.fnmatch(n, p):
            return 'part 3 of the listing or Task C'
    return None


def repo_exists(name):
    p = os.path.normpath(os.path.join(REPO, name.rstrip('/')))
    if not p.startswith(REPO + '/'):
        return False
    return os.path.exists(p)


PATHY = re.compile(r'(/|\.(txt|md|py|lean|sh|json|tsv|sha256|jsonl)$)')
total = placed = 0
for t in TEXTS:
    text = open(P6 + '/' + t, encoding='utf-8').read()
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
                say('NOT PLACED: %s line %d: %s' % (t, line_no, part))
            if '*' in part or '?' in part:
                pat = part if '/' in part else '*/' + part
                hits = sorted(k for k in known if fnmatch.fnmatch(k, pat) or fnmatch.fnmatch(os.path.basename(k), part))
                say('PATTERN: %s line %d: %s matches %d named file(s): %s' % (t, line_no, part, len(hits),
                                                                            ', '.join(hits) if hits else '-'))
say('names tested: %d; placed: %d; not placed: %d' % (total, placed, total - placed))
with open(sys.argv[1], 'x', encoding='utf-8') as fh:
    fh.write('\n'.join(out) + '\n')
