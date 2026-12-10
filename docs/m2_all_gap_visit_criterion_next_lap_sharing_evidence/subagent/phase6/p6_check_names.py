"""p6_check_names.py (subagent scratch, Phase 6, Task B). Text processing only; it starts no process. Usage:
  python3 -I p6_check_names.py [MAP]
It is p5_check_names.py for the second versions of the session's texts. For the evidence README, the nanoda README and
the commit message (P6/evidence_README_v2.md, P6/nanoda_README_v2.md, P6/commit_message_v2.txt): every file or folder
name between backticks (and, in the commit message, which has no backticks, every token that looks like a path),
resolved against (a) the session's staging listing of Phase 6 (P6/session_staging_listing.txt: Part 1 destinations,
Part 2 nanoda names, Part 3 names), (b) the subagent's staging map MAP (default: stage_map_2.tsv, the subagent's latest
map when Task B ran) and (c) for repository paths outside every evidence folder, the repository's files (an existence
test of the named path, no listing). Names inside an evidence folder of an earlier milestone are not tested (they lie
outside the subagent's reading permissions). Prints every name with its result."""
import fnmatch
import os
import re
import sys

P6 = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_phase6/'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/agv/'
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
EV = 'docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence/'
TEXTS = [('evidence_README_v2.md', ''), ('nanoda_README_v2.md', 'nanoda/'), ('commit_message_v2.txt', '')]
EXT = re.compile(r'\.(txt|md|py|json|tsv|sha256|lean|sh|jsonl)$')
MAP = sys.argv[1] if len(sys.argv) > 1 else A + 'stage_map_2.tsv'


def listing_names():
    names = set()
    part = 0
    with open(P6 + 'session_staging_listing.txt', encoding='utf-8') as handle:
        for line in handle.read().split('\n'):
            if line.startswith('Part 1'):
                part = 1
                continue
            if line.startswith('Part 2'):
                part = 2
                continue
            if line.startswith('Part 3'):
                part = 3
                continue
            first = line.split('\t')[0].strip()
            if not first or first.startswith('(') or ' ' in first:
                continue
            if part == 1:
                names.add(first)
            elif part == 2:
                names.add('nanoda/' + first)
            elif part == 3:
                names.add(first[len(EV):] if first.startswith(EV) else first)
    return names


def map_names():
    names = set()
    with open(MAP, encoding='utf-8') as handle:
        for line in handle.read().split('\n'):
            if line:
                dest = line.split('\t')[0]
                names.add(dest[len(EV):] if dest.startswith(EV) else dest)
    return names


def folders(names):
    out = set()
    for name in names:
        parts = name.split('/')
        for k in range(1, len(parts)):
            out.add('/'.join(parts[:k]) + '/')
    return out


def tokens(text, is_commit):
    if not is_commit:
        return [(m.group(1), text[:m.start()].count('\n') + 1) for m in re.finditer(r'`([^`\n]+)`', text)]
    out = []
    for number, line in enumerate(text.split('\n'), 1):
        for word in re.findall(r'[A-Za-z0-9_./*\-]+', line):
            if '/' in word or EXT.search(word):
                out.append((word.rstrip('.,;:'), number))
    return out


def main():
    session = listing_names()
    mine = map_names()
    known = session | mine
    known_folders = folders(known)
    print(f'session listing: {P6}session_staging_listing.txt; subagent map: {MAP}')
    print(f'session listing names: {len(session)}; subagent map names: {len(mine)}; overlap: {len(session & mine)}')
    for name, base in TEXTS:
        with open(P6 + name, encoding='utf-8') as handle:
            text = handle.read()
        print(f'== {P6}{name} (names relative to the evidence folder{" /" + base if base else ""})')
        last_folder = ''
        for token, line in tokens(text, name.endswith('.txt')):
            if not ('/' in token or EXT.search(token)) or ' ' in token and '/' not in token:
                continue
            if token.startswith(('#', 'lake ', 'lean ', 'sh ', 'EVIDENCE=')) or token.startswith('python'):
                continue
            t = token.strip()
            if '…' in t:
                print(f'  line {line}: {t}: elided name, not tested')
                continue
            if t.startswith(('TurmiteLean/', 'scripts/', 'docs/')) or t in ('lakefile.toml', 'lean-toolchain'):
                if t.startswith('docs/') and '_evidence' in t.split('/')[1] and not t.startswith(EV):
                    print(f'  line {line}: {t}: inside an earlier evidence folder, not tested')
                    continue
                if t.startswith(EV):
                    rel = t[len(EV):]
                    ok = rel == '' or rel in known or rel in known_folders
                    print(f'  line {line}: {t}: {"in a map" if ok else "NOT IN EITHER MAP"}')
                    continue
                if t == 'docs/m2_all_gap_visit_criterion_next_lap_sharing_report.md':
                    print(f'  line {line}: {t}: the report, Part 3 (c) of the listing')
                    continue
                ok = os.path.exists(REPO + t.rstrip('/'))
                print(f'  line {line}: {t}: repository path {"exists" if ok else "DOES NOT EXIST"}')
                continue
            rel = t
            if base and not t.startswith('../'):
                rel = base + t
            elif t.startswith('../'):
                rel = t[3:]
            if '*' in rel:
                hits = [n for n in known if fnmatch.fnmatch(n, rel)]
                print(f'  line {line}: {t}: pattern, {len(hits)} name(s) in the maps')
                continue
            if '/' not in rel.rstrip('/') and not rel.endswith('/') and base == '':
                candidates = [n for n in known if n.endswith('/' + rel) or n == rel]
                if last_folder and (last_folder + rel) in known:
                    print(f'  line {line}: {t}: in a map as {last_folder + rel}')
                elif candidates:
                    print(f'  line {line}: {t}: bare name; in the maps as {sorted(candidates)[:3]}')
                else:
                    print(f'  line {line}: {t}: bare name, NOT IN EITHER MAP')
                continue
            if '/' in rel.rstrip('/'):
                last_folder = rel.rsplit('/', 1)[0] + '/' if not rel.endswith('/') else rel
            ok = rel in known or rel in known_folders or rel.rstrip('/') + '/' in known_folders
            print(f'  line {line}: {t}: {"in a map" if ok else "NOT IN EITHER MAP"}')


main()
