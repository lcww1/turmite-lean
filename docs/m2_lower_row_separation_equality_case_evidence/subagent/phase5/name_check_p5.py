"""Phase 5, Task B: check every file name of the session's texts (and of the report's second version) against the two
staging maps (text processing only; python3 -I; starts no process).

Usage: python3 -I name_check_p5.py OUTPUT
Names are the backtick spans of the evidence README, the nanoda README and the report text, and the path-like words of
the commit message. Each is made relative to the evidence folder (nanoda README: relative to nanoda/, '../' leading
back to the folder) and looked up in: the session's staging listing (destinations; the nanoda/ names), the
subagent's staging map stage_map_1.tsv plus the names planned for stage_2 (PLANNED), the files now at the evidence
folder's root (listed by name only), the brief's list of names provided later (LATER), and, for repository paths
outside every evidence folder, the repository itself (existence only). A bare name is matched by base name, a name
ending in '/' by prefix, a name with '*' by pattern. Paths into an evidence folder of another milestone are not
looked up (rule 8 of the first brief).
"""

import fnmatch
import os
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/s/287161708042/scratchpad'
A = SP + '/lrs'
P5 = SP + '/lrs_inputs_phase5'
EVREL = 'docs/m2_lower_row_separation_equality_case_evidence'
TEXTS = [('evidence_README_v1.md', P5 + '/evidence_README_v1.md', 'ev'),
         ('nanoda_README.md', P5 + '/nanoda_README.md', 'nanoda'),
         ('commit_message_v1.txt', P5 + '/commit_message_v1.txt', 'commit'),
         ('main_text_v2_dry4.md', A + '/final/main_text_v2_dry4.md', 'ev')]
PLANNED = ['subagent/phase1/shasum_tracked_check_summary.txt',
           'subagent/driver_development/shasum_tracked_check_p2_summary.txt',
           'subagent/runs_of_record/shasum_tracked_check_p3_summary.txt',
           'subagent/phase4/make_stage_2.py'] + ['subagent/report/' + n for n in (
    'assemble_main_text_v1.py', 'main_text_v2_template.md', 'quote_check_main_text_v1.py',
    'quote_check_main_text_v2_out.txt', 'count_main_text_v2.py', 'counts_main_text_v2.txt', 'claims_v2.py',
    'claims_v2.txt', 'diff_v1_r1_to_v2.txt', 'main_text_v1_r1.md')]
LATER = ['orchestrator_checks/check_after_phase*_output.txt', 'orchestrator_checks/main_text_check_output_v*.txt',
         'orchestrator_checks/check_subagent_stage_*_output.txt', 'process/subagent_handback_*.txt',
         'process/briefs/*', 'subagent/report/*']
EXT = re.compile(r'\.(txt|md|py|lean|sh|json|jsonl|tsv|sha256)$')


def load():
    session = []
    for line in open(P5 + '/session_staging_listing.txt', encoding='utf-8'):
        line = line.rstrip('\n')
        if not line or line.startswith('#'):
            continue
        session.append(line.split('\t')[0])
    mine = []
    for line in open(A + '/stage_map_1.tsv', encoding='utf-8'):
        d = line.split('\t')[0]
        mine.append(d[len(EVREL) + 1:])
    mine += PLANNED
    root = sorted(os.listdir(REPO + '/' + EVREL))
    return session, mine, root


def candidates(token, kind):
    out = []
    for part in re.split(r'[\s=(),;]+', token):
        part = part.strip('`.,;:')
        if not part or part.startswith('<') or part.startswith('…') or '<scratch>' in part:
            continue
        if '/' in part or EXT.search(part):
            out.append(part)
    return out


def normalise(name, kind):
    if name.startswith(EVREL + '/'):
        return 'ev', name[len(EVREL) + 1:]
    if name.startswith('../'):
        return 'ev', name[3:]
    if re.match(r'(docs|scripts|TurmiteLean|\.\./\.\.)/', name) or name in ('TurmiteLean.lean',):
        return 'repo', name
    if kind == 'nanoda' and '/' in name and not name.startswith('nanoda/'):
        return 'ev', 'nanoda/' + name
    return 'ev', name


def lookup(rel, session, mine, root):
    hits = []
    pools = (('SESSION', session), ('MINE', mine), ('EV-ROOT', root))
    for label, pool in pools:
        if '*' in rel:
            if any(fnmatch.fnmatch(p, rel) or fnmatch.fnmatch(os.path.basename(p), rel) for p in pool):
                hits.append(label)
        elif rel.endswith('/'):
            if any(p.startswith(rel) for p in pool):
                hits.append(label)
        elif '/' not in rel:
            if rel in pool or any(os.path.basename(p) == rel for p in pool):
                hits.append(label)
        else:
            if rel in pool:
                hits.append(label)
    if not hits:
        for pattern in LATER:
            if fnmatch.fnmatch(rel, pattern) or (rel.endswith('/') and pattern.startswith(rel)):
                hits.append('LATER')
                break
    return hits


def main():
    if len(sys.argv) != 2 or os.path.exists(sys.argv[1]):
        print('usage: name_check_p5.py OUTPUT (a new file)', file=sys.stderr)
        return 2
    session, mine, root = load()
    rep = ['name check (Phase 5, Task B): %d session destinations, %d subagent destinations (stage_map_1.tsv and %d '
           'planned), %d files at the evidence folder root' % (len(session), len(mine), len(PLANNED), len(root))]
    missing = []
    for label, path, kind in TEXTS:
        lines = open(path, encoding='utf-8').read().split('\n')
        seen = 0
        for n, line in enumerate(lines, 1):
            if kind == 'commit':
                tokens = re.findall(r'[A-Za-z0-9_.\-]*/[A-Za-z0-9_./*\-]*|[A-Za-z0-9_\-]+\.(?:txt|md|py|lean|sh)\b',
                                    line)
            else:
                tokens = re.findall(r'`([^`]+)`', line)
            for tok in tokens:
                for name in candidates(tok, kind):
                    where, rel = normalise(name, kind)
                    seen += 1
                    if where == 'repo':
                        if re.match(r'docs/[^/]*_evidence', rel) and not rel.startswith(EVREL):
                            status = 'not looked up (an evidence folder of another milestone)'
                        elif rel.startswith('../../'):
                            status = 'not looked up (outside the repository)'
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
