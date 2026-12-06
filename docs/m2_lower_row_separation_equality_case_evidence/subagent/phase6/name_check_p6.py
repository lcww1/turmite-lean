"""Phase 6, Task B: check every file name of the session's second versions (and of the report's third version) against
the session's second listing and the subagent's map (text processing only; python3 -I; starts no process).

Usage: python3 -I name_check_p6.py OUTPUT
As name_check_p5.py, with its three faults of Phase 5 fixed: a leading '../' is kept (Phase 5 stripped the dots);
in the nanoda README the folders scripts/, coverage/, manifests/, step_outputs/, logs/, configs/ and controls/ are
nanoda's own (Phase 5 took scripts/ for the repository's); a bare folder name ('briefs/') is matched where it occurs
as a path component, a bare file name by base name. Pools: the session's listing (both parts, the report given as
'../m2_lower_row_separation_equality_case_report.md'), the subagent's map stage_map_2.tsv with the names planned for
stage_3 (PLANNED), the files now at the evidence folder's root, and, for repository paths outside every evidence
folder, the repository itself (existence only). Paths into an evidence folder of another milestone are not looked up.
"""

import fnmatch
import os
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/s/287161708042/scratchpad'
A = SP + '/lrs'
P6 = SP + '/lrs_inputs_phase6'
EVREL = 'docs/m2_lower_row_separation_equality_case_evidence'
TEXTS = [('evidence_README_v2.md', P6 + '/evidence_README_v2.md', 'ev'),
         ('nanoda_README_v2.md', P6 + '/nanoda_README_v2.md', 'nanoda'),
         ('commit_message_v2.txt', P6 + '/commit_message_v2.txt', 'commit'),
         ('main_text_v3_dry3.md', A + '/final/main_text_v3_dry3.md', 'ev')]
PLANNED = ['subagent/phase6/' + n for n in ('make_stage_3.py', 'state_check_p6_digests.txt', 'name_check_p6.py',
                                            'name_check_p6_out.txt')] + \
          ['subagent/report/' + n for n in ('main_text_v3_template.md', 'quote_check_main_text_v3_out.txt',
                                            'counts_main_text_v3.txt', 'claims_v3.py', 'claims_v3.txt',
                                            'diff_v2_to_v3.txt', 'main_text_v2.md')]
NANODA_DIRS = ('scripts/', 'coverage/', 'manifests/', 'step_outputs/', 'logs/', 'configs/', 'controls/')
EXT = re.compile(r'\.(txt|md|py|lean|sh|json|jsonl|tsv|sha256)$')


def load():
    session = []
    for line in open(P6 + '/session_staging_listing.txt', encoding='utf-8'):
        line = line.rstrip('\n')
        if not line or line.startswith('#'):
            continue
        session.append(line.split('\t')[0])
    mine = [line.split('\t')[0][len(EVREL) + 1:] for line in open(A + '/stage_map_2.tsv', encoding='utf-8')]
    mine += PLANNED
    root = sorted(os.listdir(REPO + '/' + EVREL))
    return session, mine, root


def candidates(token):
    out = []
    for part in re.split(r'[\s=(),;]+', token):
        part = part.strip('`').rstrip('.,;:')
        if not part or part.startswith('<') or part.startswith('…') or '<scratch>' in part:
            continue
        if '/' in part or EXT.search(part):
            out.append(part)
    return out


def normalise(name, kind):
    if name.startswith(EVREL + '/'):
        return 'ev', name[len(EVREL) + 1:]
    if name == EVREL + '/' or name == EVREL:
        return 'ev', ''
    if name.startswith('../'):
        rest = name[3:]
        if kind == 'nanoda':
            return 'ev', rest
        return 'ev', name
    if kind == 'nanoda' and name.startswith(NANODA_DIRS) and not name.startswith('scripts/plateau'):
        return 'ev', 'nanoda/' + name
    if re.match(r'(docs|scripts|TurmiteLean)/', name) or name == 'TurmiteLean.lean':
        if name == 'docs/m2_lower_row_separation_equality_case_report.md':
            return 'ev', '../m2_lower_row_separation_equality_case_report.md'
        return 'repo', name
    return 'ev', name


def lookup(rel, session, mine, root):
    hits = []
    for label, pool in (('SESSION', session), ('MINE', mine), ('EV-ROOT', root)):
        if rel == '':
            hits.append(label)
        elif '*' in rel:
            if any(fnmatch.fnmatch(p, rel) or fnmatch.fnmatch(os.path.basename(p), rel) for p in pool):
                hits.append(label)
        elif rel.endswith('/'):
            if any(p.startswith(rel) or ('/' + rel) in ('/' + p) for p in pool):
                hits.append(label)
        elif '/' not in rel:
            if any(p == rel or os.path.basename(p) == rel for p in pool):
                hits.append(label)
        elif rel in pool:
            hits.append(label)
    return hits


def main():
    if len(sys.argv) != 2 or os.path.exists(sys.argv[1]):
        print('usage: name_check_p6.py OUTPUT (a new file)', file=sys.stderr)
        return 2
    session, mine, root = load()
    rep = ['name check (Phase 6, Task B): %d session destinations, %d subagent destinations (stage_map_2.tsv and %d '
           'planned), %d files at the evidence folder root' % (len(session), len(mine), len(PLANNED), len(root))]
    missing = []
    for label, path, kind in TEXTS:
        seen = 0
        for n, line in enumerate(open(path, encoding='utf-8').read().split('\n'), 1):
            if kind == 'commit':
                tokens = re.findall(r'[A-Za-z0-9_.\-]*/[A-Za-z0-9_./*\-]*|[A-Za-z0-9_\-]+\.(?:txt|md|py|lean|sh)\b',
                                    line)
            else:
                tokens = re.findall(r'`([^`]+)`', line)
            for tok in tokens:
                for name in candidates(tok):
                    where, rel = normalise(name, kind)
                    seen += 1
                    if where == 'repo':
                        if re.match(r'docs/[^/]*_evidence', rel) and not rel.startswith(EVREL):
                            status = 'not looked up (an evidence folder of another milestone)'
                        elif '*' in rel:
                            status = 'REPO pattern'
                        else:
                            status = 'REPO exists' if os.path.exists(REPO + '/' + rel.rstrip('/')) else 'REPO MISSING'
                    else:
                        hits = lookup(rel, session, mine, root)
                        status = '+'.join(hits) if hits else 'NOT PROVIDED'
                    rep.append('%s:%d | %s | %s | %s' % (label, n, name, rel, status))
                    if status in ('NOT PROVIDED', 'REPO MISSING'):
                        missing.append('%s:%d %s (%s)' % (label, n, name, rel))
        rep.append('%s: %d names looked at' % (label, seen))
    rep.append('NOT PROVIDED or MISSING: %d' % len(missing))
    rep.extend('  ' + m for m in missing)
    with open(sys.argv[1], 'x', encoding='utf-8') as h:
        h.write('\n'.join(rep) + '\n')
    print(rep[0])
    for line in rep:
        if line.endswith('names looked at'):
            print(line)
    print('NOT PROVIDED or MISSING: %d' % len(missing))
    for m in missing:
        print('  ' + m)
    return 0


if __name__ == '__main__':
    sys.exit(main())
