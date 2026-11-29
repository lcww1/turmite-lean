"""readme_names_final.py -- Phase 5 step 1 (kie): every name that the THIRD version of the session's evidence README
writes between backticks, resolved against what the folder will hold: the session's staging manifest
(SP/kie_stage_1/MANIFEST.txt), the subagent's final map of step 4 as planned (A/last_map_p4.tsv, the destinations of
A/last_map_pending_p4.txt that this phase makes, and the files that this phase adds, listed below), the fourteen
files of EV now, and the repository (a path that exists now; and one name of the previous milestone's folder that the
session's message gives, looked up by `git -C REPO ls-files` of that one path). The other way round, every folder of
those lists is reported with the README lines that name it. Classes and resolution as in readme_names_pass2.py.
Reads only (one git ls-files of one path); writes OUT (mode 'x') and prints it.
Usage: python3 -I readme_names_final.py OUT.txt      ASCII (U+2026 is built from its code point)."""
import os, re, subprocess, sys

SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
A = SP + '/kie'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVR = 'docs/m2_kernel_identities_empty_directory_guard_evidence'
ELL = chr(0x2026)
README = SP + '/kie_inputs_phase5/texts/evidence_README.md'
PREVIOUS = 'docs/m2_audit_names_guard_identity_anchor_e_evidence/process/stage_nfa.py'   # named in the session's message
P5 = [EVR + '/process/' + s for s in ('check_of_session_texts_final.txt', 'readme_names_final.py',
                                       'readme_names_final_output.txt', 'check_my_names_in_readme.py',
                                       'check_my_names_in_readme_output.txt')]
P5 += [EVR + '/process/subagent/' + s for s in ('phase5_preflight_step0.txt', 'check_stage_session.py',
                                                 'check_stage_session_output.txt', 'phase5_session_placement_check.py',
                                                 'phase5_session_placement_check.txt', 'last_map_final.tsv',
                                                 'make_last_map_final.py', 'check_last_map_final.py',
                                                 'check_last_map_final_output.txt', 'make_last_stage.py')]
OUT = open(sys.argv[1], 'x', encoding='utf-8')


def say(s=''):
    OUT.write(s + '\n')
    print(s)


lists = {}
lists['session manifest'] = [l.split('  ')[2] for l in open(SP + '/kie_stage_1/MANIFEST.txt', encoding='utf-8') if l.strip()]
planned = [l.split('\t')[0] for l in open(A + '/last_map_p4.tsv', encoding='utf-8') if l.strip()]
planned += [l.split('\t')[0] for l in open(A + '/last_map_pending_p4.txt', encoding='utf-8') if l.strip()
            and not l.startswith((EVR + '/process/review_of_session_texts_pass3.txt', EVR + '/process/inventory.txt'))]
planned += P5
lists['subagent final map as planned'] = planned
lists['EV now'] = sorted(EVR + '/' + n for n in os.listdir(os.path.join(REPO, EVR)))
lists['inventory (step 5, placed by install)'] = [EVR + '/process/inventory.txt']
tracked = subprocess.run(['git', '-C', REPO, 'ls-files', '--', os.path.join(REPO, PREVIOUS)], capture_output=True,
                         text=True, check=True).stdout.split()
lists['repository, tracked (git ls-files of the one path)'] = tracked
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
say('readme_names_final.py -- the backticked names of ' + README)
for src, paths in lists.items():
    say(f'  list {src}: {len(paths)} paths')


def wild(name):
    return re.compile('^' + '.*'.join(re.escape(x) for x in name.split(ELL)) + '$')


def resolve(name):
    if name.startswith(('docs/', 'scripts/', 'TurmiteLean/', '.lake/')):
        path = name.rstrip('/')
        hits = sorted(s for p, srcs in files.items() for s in srcs if p == path)
        hits += sorted(s for f, srcs in folders.items() for s in srcs if f == path)
        if os.path.lexists(os.path.join(REPO, path)):
            hits.append('repository (exists now)')
        return ('repository path', sorted(set(hits)))
    if name.endswith('/'):
        rel = name.rstrip('/')
        return ('folder', sorted({f'{f}/ ({", ".join(sorted(srcs))})' for f, srcs in folders.items()
                                  if f == EVR + '/' + rel or f.endswith('/' + rel)}))
    rx = wild(name)
    hits = []
    for p, srcs in files.items():
        rel = p[len(EVR) + 1:] if p.startswith(EVR + '/') else p
        if rx.match(rel) or rx.match(os.path.basename(p)):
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


lines = open(README, encoding='utf-8').read().split('\n')
seen = {}
for no, line in enumerate(lines, 1):
    for m in re.finditer(r'`([^`]+)`', line):
        seen.setdefault(m.group(1), []).append(no)
say('')
say(f'== the {len(seen)} distinct backticked names, in order of first appearance (line numbers)')
unresolved, counts = [], {}
for name, nos in seen.items():
    k = kind_of(name)
    if k:
        counts[k] = counts.get(k, 0) + 1
        say(f'  [{k}] {name!a}  lines {nos}')
        continue
    k, hits = resolve(name)
    counts[k] = counts.get(k, 0) + 1
    if hits:
        say(f'  [{k}] {name!a}  lines {nos}: found {len(hits)}: ' + '; '.join(hits[:4]) + (' ...' if len(hits) > 4 else ''))
    else:
        unresolved.append((name, nos))
        say(f'  [{k}] {name!a}  lines {nos}: NOT FOUND')
say('')
say('counts by class: ' + ', '.join(f'{k} {v}' for k, v in sorted(counts.items())))
say(f'file and folder names not found: {len(unresolved)}')
for name, nos in unresolved:
    say(f'  {name!a} (lines {nos})')
say('')
say('== every folder at or under EV in the lists, and the README lines that name it (backticked or not)')
for f in sorted(folders):
    rel = f[len(EVR) + 1:] if f != EVR else ''
    if not rel:
        continue
    last = rel.split('/')[-1]
    named_full = [no for no, l in enumerate(lines, 1) if (rel + '/') in l]
    named_last = [no for no, l in enumerate(lines, 1) if ('`' + last + '/`') in l]
    verdict = 'named in full' if named_full else ('named by its last component' if named_last else 'NOT NAMED')
    say(f'  {rel}/  [{", ".join(sorted(folders[f]))}]  {verdict}  lines {named_full or named_last}')
OUT.close()
