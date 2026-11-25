#!/usr/bin/env python3
"""Orchestrator: import closure of the nine new Highways modules inside the repository, compared with the 53-module
library closure of the M5's EdgeClock chain (my list). Reads import lines only, and only of files that are tracked
and are not one of the six closed Replay modules (names taken from git ls-files; refuses otherwise). For each library
module of the 53 that is NOT in the new closure, lists its elaboration-affecting command lines."""
import re, subprocess, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
tracked = set(subprocess.run(['git', '-C', REPO, 'ls-files'], capture_output=True, text=True, check=True).stdout.split('\n'))
CLOSED = re.compile(r'BlankReplay(Candidates|Correspondence|Coverage|Observation|State)|ReplayTraversal')
NEW = ['WordWalker', 'FourLeftFourRight', 'GrowthClock', 'AreaClock', 'ZeroTours', 'TourStarts', 'Clock', 'EdgeClock', 'VisitedBridge']
def path_of(mod): return mod.replace('.', '/') + '.lean'
def imports(mod, new_ok=False):
    rel = path_of(mod)
    if CLOSED.search(rel): sys.exit('REFUSED (closed module): ' + rel)
    if rel not in tracked and not (new_ok and rel.startswith('TurmiteLean/Highways/')): sys.exit('REFUSED (not tracked): ' + rel)
    out = []
    for line in open(REPO + '/' + rel, encoding='utf-8'):
        m = re.match(r'^import\s+(\S+)', line)
        if m: out.append(m.group(1))
        elif line.strip() and not line.startswith(('--', '/-', 'import')) and out: break
    return out
seen, order, todo = set(), [], ['TurmiteLean.Highways.' + n for n in NEW]
direct = {}
while todo:
    m = todo.pop()
    if m in seen or not m.startswith('TurmiteLean'): continue
    seen.add(m); order.append(m)
    imp = imports(m, new_ok=True); direct[m] = imp
    todo += imp
lib = sorted(m for m in seen if not m.startswith('TurmiteLean.Highways.'))
print('new modules and their direct imports:')
for n in NEW: print('   %-18s %s' % (n, direct['TurmiteLean.Highways.' + n]))
print('closure of the nine new modules: %d modules = 9 new + %d library' % (len(seen), len(lib)))
old = [l.strip() for l in open(SP + '/gci_sources/inventory/m2_library_closure_from_edgeclock.txt') if l.strip()]
old = sorted(set(x.replace('/', '.').replace('.lean', '') if x.endswith('.lean') else x for x in old))
print('M5 chain library closure (my list): %d' % len(old))
print('in the M5 chain closure but not in the new closure:', sorted(set(old) - set(lib)))
print('in the new closure but not in the M5 chain closure:', sorted(set(lib) - set(old)))
print('closed module in the new closure:', [m for m in lib if CLOSED.search(m)], '| Parity.All in it:', 'TurmiteLean.Parity.All' in lib)
CMD = re.compile(r"^\s*(?:@\[[^\]]*\]|(?:local |scoped )?(?:instance|notation|infix[lr]?|prefix|postfix|macro(?:_rules)?|syntax|elab(?:_rules)?)\b|attribute\b|deriving\b|export\b|set_option\b|universe\b)")
for m in sorted(set(old) - set(lib)):
    rel = path_of(m)
    if CLOSED.search(rel) or rel not in tracked: sys.exit('REFUSED: ' + rel)
    rows = [(k, l.rstrip()[:150]) for k, l in enumerate(open(REPO + '/' + rel, encoding='utf-8'), 1) if CMD.match(l) or ' deriving ' in l]
    print('   %s: %d elaboration-affecting command lines' % (m, len(rows)))
    for k, l in rows: print('      %4d: %s' % (k, l))
open(SP + '/review_gci/new_closure_modules.txt', 'w').write('\n'.join(sorted(seen)) + '\n')
print('written: review_gci/new_closure_modules.txt (%d lines)' % len(seen))
