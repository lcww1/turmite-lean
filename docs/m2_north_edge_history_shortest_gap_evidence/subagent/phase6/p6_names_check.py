"""Text processing only (Phase 6, Task B; made from p5_names_check.py by asserted replacements): check the file names that three texts of the session name against the two
maps: the session's staging listing (its Parts 1 to 3) and the subagent's staging map (stage_2, plus the folder
that its third tree adds, subagent/phase6/).

  python3 -I p5_names_check.py OUT

Names: every backticked token of the evidence README and of the nanoda README that looks like a file or folder name
(it holds a slash or ends in a file extension), and every such plain token of the commit message. A name is resolved
in this order: an exact destination (relative to the evidence folder; for the nanoda README also relative to nanoda/);
a repository file of TurmiteLean/ or scripts/ (existence only); a glob over the destinations; a unique destination with
the same last component (reported as BASENAME). Writes OUT (exclusive creation) and prints the names not resolved.
Starts no process; reads only the named inputs and tests the existence of repository files by name.
"""
import fnmatch
import os
import re
import sys

P5 = '/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_phase6'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/neh'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVP = 'docs/m2_north_edge_history_shortest_gap_evidence/'


def listing_names():
    names = set()
    part = 0
    for line in open(P5 + '/session_staging_listing.txt', encoding='utf-8'):
        line = line.rstrip('\n')
        if line.startswith('Part 1'):
            part = 1
        elif line.startswith('Part 2'):
            part = 2
        elif line.startswith('Part 3'):
            part = 3
        if not line or line.startswith(('Part', '(', 'THE ')) or line.startswith('    '):
            continue
        first = line.split('\t')[0].strip()
        if part == 2:
            names.add('nanoda/' + first)
        elif part in (1, 3) and re.fullmatch(r'[A-Za-z0-9_./*-]+', first):
            names.add(first)
    return names


def stage_names():
    names = set()
    for line in open(A + '/stage_map_2.tsv', encoding='utf-8'):
        dest = line.split('\t')[0]
        names.add(dest[len(EVP):] if dest.startswith(EVP) else dest)
    return names


def candidates(text, plain):
    tokens = re.findall(r'`([^`]+)`', text) if not plain else re.findall(r'[A-Za-z0-9_./*-]+', text)
    out = []
    for token in tokens:
        token = token.strip().rstrip('.,;:')
        if ' ' in token or not token:
            continue
        if '/' in token or re.search(r'\.(txt|md|py|lean|sh|json|jsonl|tsv|sha256)$', token):
            if re.fullmatch(r'[A-Za-z0-9_./*<>-]+', token) and not token.startswith(('http', '.')) or token.startswith('../'):
                out.append(token)
    return out


def resolve(name, dests, nanoda_relative):
    trials = [name]
    if nanoda_relative:
        trials.insert(0, 'nanoda/' + name)
        if name.startswith('../'):
            trials.insert(0, name[3:])
    for trial in trials:
        if trial in dests or trial.rstrip('/') in {d.rstrip('/') for d in dests}:
            return 'EXACT ' + trial
        if trial.endswith('/') and any(d.startswith(trial) for d in dests):
            return 'FOLDER ' + trial
    if name.startswith(('TurmiteLean/', 'scripts/', 'docs/')):
        if os.path.isfile(REPO + '/' + name) or os.path.isdir(REPO + '/' + name):
            return 'REPOSITORY ' + name
        if name.startswith('docs/m2_north_edge_history_shortest_gap'):
            return 'MILESTONE PATH (placed later) ' + name
    for trial in trials:
        if '*' in trial:
            hits = fnmatch.filter(sorted(dests), trial)
            if hits:
                return f'GLOB {len(hits)}: ' + ', '.join(hits[:4])
    base = name.rstrip('/').split('/')[-1]
    hits = sorted(d for d in dests if d.rstrip('/').split('/')[-1] == base)
    if len(hits) == 1:
        return 'BASENAME ' + hits[0]
    if hits:
        return f'BASENAME {len(hits)} candidates: ' + ', '.join(hits[:4])
    return 'NOT FOUND'


def main(out_path):
    dests = listing_names() | stage_names()
    dests |= {'subagent/phase6/', 'subagent/', 'process/', 'orchestrator_checks/', 'nanoda/'}
    out = [f'destinations known: {len(dests)} (the session listing and stage_map_2.tsv, plus the folder of the third tree)']
    texts = [('evidence_README_v2.md', False, False), ('nanoda_README_v2.md', False, True),
             ('commit_message_v2.txt', True, False)]
    unresolved = 0
    for name, plain, nanoda_relative in texts:
        lines = open(f'{P5}/{name}', encoding='utf-8').read().split('\n')
        seen = set()
        out.append(f'== {name}')
        for number, line in enumerate(lines, 1):
            for token in candidates(line, plain):
                if (token, number) in seen:
                    continue
                seen.add((token, number))
                verdict = resolve(token, dests, nanoda_relative)
                if verdict == 'NOT FOUND':
                    unresolved += 1
                out.append(f'{name}:{number} | {token} | {verdict}')
    out.append(f'names not resolved: {unresolved}')
    with open(out_path, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(out) + '\n')
    for line in out:
        if line.endswith('NOT FOUND') or 'candidates' in line or line.startswith(('==', 'names not', 'destinations')):
            print(line)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('usage: p5_names_check.py OUT')
    main(sys.argv[1])
