#!/usr/bin/env python3
"""Orchestrator (plateau reduction): import closure, inside the repository, of a list of root modules.

usage: python3 -I closure_pr.py <out list> <root module> [<root module> ...]
Reads import lines only, and only of files that are tracked or lie under TurmiteLean/Highways, and never one of the
six closed Replay modules: an import that names a closed module is recorded by name and NOT opened. Prints the
closure size, the modules beyond the previous round's 60-module closure, and per root its own closure size.
"""
import re
import subprocess
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
out_path = sys.argv[1]
roots = sys.argv[2:]
tracked = set(subprocess.run(['git', '-C', REPO, 'ls-files'], capture_output=True, text=True, check=True).stdout.split('\n'))
CLOSED = re.compile(r'BlankReplay(Candidates|Correspondence|Coverage|Observation|State)|ReplayTraversal')


def imports(mod):
    rel = mod.replace('.', '/') + '.lean'
    if CLOSED.search(rel):
        return None
    if rel not in tracked and not rel.startswith('TurmiteLean/Highways/'):
        sys.exit('REFUSED (not tracked): ' + rel)
    out = []
    for line in open(REPO + '/' + rel, encoding='utf-8'):
        m = re.match(r'^import\s+(\S+)', line)
        if m:
            out.append(m.group(1))
        elif line.strip() and not line.startswith(('--', '/-', 'import')) and out:
            break
    return out


def closure(rs):
    seen, closed, todo = set(), set(), list(rs)
    while todo:
        m = todo.pop()
        if m in seen or m in closed or not m.startswith('TurmiteLean'):
            continue
        imp = imports(m)
        if imp is None:
            closed.add(m)
            continue
        seen.add(m)
        todo += imp
    return seen, closed


old = set(l.strip() for l in open(SP + '/review_gci/new_closure_modules.txt') if l.strip())
print('previous round closure list: %d modules' % len(old))
for r in roots:
    s, c = closure([r])
    print('root %-52s closure %3d | closed modules named in it: %s' % (r, len(s), sorted(c)))
s, c = closure(roots)
print('all roots together: %d modules | closed modules named: %s' % (len(s), sorted(c)))
extra = sorted(s - old)
print('beyond the previous 60: %d' % len(extra))
for m in extra:
    print('   ', m)
print('previous modules not in this closure:', sorted(old - s))
with open(out_path, 'w') as f:
    for m in sorted(s):
        f.write(m + '\n')
