"""readme_names_pass2.py -- Phase 4 (kie), part (b) of the second reading of the session's texts: every name that the
second version of the evidence README writes between backticks, resolved against the four lists of what the folder
will hold, and the other way round every folder of those lists against the README's text. Reads only; writes OUT
(mode 'x') and prints it.
Lists: IN4/session_tree_list.txt (the session's tree: 'docs/... <- SP/...' lines), A/last_map.tsv (the subagent's map:
destination TAB source), the subagent's pending lists (A/last_map_pending_final.txt and, if it exists,
A/last_map_pending_p4.txt), and the fourteen files of EV as they are in the repository (os.listdir, read only).
A backticked name is classed first: a suffix ('.lean', '.sh.txt', ...), the branch name, a commit hash, a phrase or a
command (it holds a space and no '/'), a word (no '/' and no '.ext'); every other name is a file or folder name and
is resolved: a name beginning 'docs/', 'scripts/', 'TurmiteLean/' or '.lake/' against the repository (it exists, or a
list has it); any other against EV: the path EV/<name>, or, for a bare name, any listed path ending '/<name>';
U+2026 in a name stands for any run of characters. A folder name (ending '/') matches a folder of the lists.
Usage: python3 -I readme_names_pass2.py OUT.txt      ASCII (U+2026 and the README's characters are built from code
points)."""
import os, re, sys

SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
A = SP + '/kie'
IN4 = SP + '/kie_inputs_phase4'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVR = 'docs/m2_kernel_identities_empty_directory_guard_evidence'
ELL = chr(0x2026)
README = IN4 + '/texts/evidence_README.md'
OUT = open(sys.argv[1], 'x', encoding='utf-8')


def say(s=''):
    OUT.write(s + '\n')
    print(s)


lists = {}
lists['session tree'] = [l.split('  <-  ')[0].strip() for l in open(IN4 + '/session_tree_list.txt', encoding='utf-8')
                         if l.startswith('docs/')]
lists['subagent map'] = [l.split('\t')[0] for l in open(A + '/last_map.tsv', encoding='utf-8') if l.strip()]
for name in ('last_map_pending_final.txt', 'last_map_pending_p4.txt'):
    p = A + '/' + name
    if os.path.exists(p):
        lists['subagent pending (' + name + ')'] = [l.split('\t')[0] for l in open(p, encoding='utf-8') if l.strip()]
lists['EV now'] = sorted(EVR + '/' + n for n in os.listdir(os.path.join(REPO, EVR)))
files = {}
for src, paths in lists.items():
    for p in paths:
        files.setdefault(p, set()).add(src)
folders = {}
for p, srcs in files.items():
    d = os.path.dirname(p)
    while d.startswith(EVR):
        folders.setdefault(d, set()).update(srcs)
        d = os.path.dirname(d)
say('readme_names_pass2.py -- the backticked names of ' + README)
for src, paths in lists.items():
    say(f'  list {src}: {len(paths)} paths')
say(f'  distinct files {len(files)}; folders at or under EV {len(folders)}')


def wild(name):
    return re.compile('^' + '.*'.join(re.escape(x) for x in name.split(ELL)) + '$')


def resolve(name):
    """returns (kind, [where ...])"""
    if name.startswith(('docs/', 'scripts/', 'TurmiteLean/', '.lake/')):
        path = name.rstrip('/')
        hits = sorted(s for p, srcs in files.items() for s in srcs if p == path)
        hits += sorted(s for f, srcs in folders.items() for s in srcs if f == path)
        if os.path.lexists(os.path.join(REPO, path)):
            hits.append('repository (exists now)')
        return ('repository path', sorted(set(hits)))
    if name.endswith('/'):
        rel = name.rstrip('/')
        hits = sorted({f'{f}/ ({", ".join(sorted(srcs))})' for f, srcs in folders.items()
                       if f == EVR + '/' + rel or f.endswith('/' + rel) or (f == EVR and rel == '')})
        return ('folder', hits)
    rx = wild(name)
    hits = []
    for p, srcs in files.items():
        rel = p[len(EVR) + 1:] if p.startswith(EVR + '/') else p
        if rx.match(rel) or rx.match(os.path.basename(p)) or (('/' not in name) and rx.match(p.rsplit('/', 1)[-1])):
            hits.append(f'{p} ({", ".join(sorted(srcs))})')
    return ('file', sorted(set(hits)))


def kind_of(name):
    if name.startswith('.') and '/' not in name and not name.startswith('.lake'):
        return 'suffix'
    if name.startswith('lean/m2-'):
        return 'branch name'
    if re.fullmatch(r'[0-9a-f]{8,40}', name):
        return 'commit hash'
    if ' ' in name and '/' not in name:
        return 'phrase or command'
    if '/' not in name and not re.search(r'\.[A-Za-z0-9]+$', name) and ELL not in name:
        return 'word'
    return None


text = open(README, encoding='utf-8').read()
lines = text.split('\n')
seen = {}
for no, line in enumerate(lines, 1):
    for m in re.finditer(r'`([^`]+)`', line):
        seen.setdefault(m.group(1), []).append(no)
say('')
say(f'== the {len(seen)} distinct backticked names, in order of first appearance (line numbers)')
unresolved = []
counts = {}
for name, nos in seen.items():
    k = kind_of(name)
    if k:
        counts[k] = counts.get(k, 0) + 1
        say(f'  [{k}] {name!a}  lines {nos}')
        continue
    k, hits = resolve(name)
    counts[k] = counts.get(k, 0) + 1
    if hits:
        say(f'  [{k}] {name!a}  lines {nos}: found {len(hits)}: ' + '; '.join(hits[:6]) + (' ...' if len(hits) > 6 else ''))
    else:
        unresolved.append((name, nos))
        say(f'  [{k}] {name!a}  lines {nos}: NOT FOUND in any list or in the repository')
say('')
say('counts by class: ' + ', '.join(f'{k} {v}' for k, v in sorted(counts.items())))
say(f'file and folder names not found: {len(unresolved)}')
for name, nos in unresolved:
    say(f'  {name!a} (lines {nos})')
say('')
say('== every folder at or under EV in the lists, and the README lines that name it (backticked or not)')
for f in sorted(folders):
    rel = f[len(EVR) + 1:] if f != EVR else ''
    last = rel.split('/')[-1] if rel else ''
    if not rel:
        say(f'  EV itself: the README is its own top level ({", ".join(sorted(folders[f]))})')
        continue
    named_full = [no for no, l in enumerate(lines, 1) if (rel + '/') in l]
    named_last = [no for no, l in enumerate(lines, 1) if ('`' + last + '/`') in l]
    verdict = ('named in full' if named_full else ('named by its last component' if named_last else 'NOT NAMED'))
    say(f'  {rel}/  [{", ".join(sorted(folders[f]))}]  {verdict}  lines {named_full or named_last}')
OUT.close()
