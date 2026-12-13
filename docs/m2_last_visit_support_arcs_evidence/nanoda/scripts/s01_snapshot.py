"""Step 1. Snapshot of the sources that the focused audit builds: every TurmiteLean/Highways/PlateauLastVisitSupportArcs module of the
working tree and the import closure of those modules inside TurmiteLean (import lines only are interpreted; file bytes are
copied and hashed, never displayed). Refuses source commands that would execute code at build time, as the reviewed
scope.py does. Writes W/snapshot, W/manifests/snapshot.sha256, W/coverage/module-imports.json, import-roots.txt."""
import json, re, shutil, sys
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from common import *

assert not W.exists(), 'workspace exists: ' + str(W)
(W / 'snapshot').mkdir(parents=True)
for d in ('manifests', 'coverage', 'logs', 'configs', 'exports', 'controls', 'olean'):
    (W / d).mkdir()


def code(src):
    parts = re.split(r'(/-|-/|--[^\n]*)', src)
    depth, out = 0, []
    for x in parts:
        if x == '/-': depth += 1
        elif x == '-/' and depth: depth -= 1
        elif depth or x.startswith('--'): out.append('\n' * x.count('\n'))
        else: out.append(x)
    return ''.join(out)


new = sorted(p for p in (REPO / 'TurmiteLean/Highways/PlateauLastVisitSupportArcs').glob('*.lean'))
assert new, 'no PlateauLastVisitSupportArcs modules'
CLOSED = re.compile(r'BlankReplay(Candidates|Correspondence|Coverage|Observation|State)|ReplayTraversal')
closed_in_closure = []
todo = ['.'.join(p.relative_to(REPO).with_suffix('').parts) for p in new]
graph = {}
while todo:
    mod = todo.pop()
    if mod in graph:
        continue
    if CLOSED.search(mod):                          # a closed module: its bytes are copied, hashed and compiled; only its
        closed_in_closure.append(mod)               # import lines are interpreted; nothing of it is displayed
    f = REPO / pathlib.Path(*mod.split('.')).with_suffix('.lean')
    assert f.is_file(), f
    src = code(f.read_text(encoding='utf-8'))
    if re.search(r'^\s*(#(?:eval|reduce|compile)\b|run_cmd\b|(?:builtin_)?initialize\b)', src, re.M):
        raise ValueError('source command to review before build: ' + str(f))
    deps = [s for ln in re.findall(r'^\s*(?:(?:public|meta|private)\s+)*import[ \t]+([^\n]*)', src, re.M) for s in ln.split() if s.startswith('TurmiteLean')]
    graph[mod] = deps
    todo.extend(deps)
rows = []
for mod in sorted(graph):
    rel = pathlib.Path(*mod.split('.')).with_suffix('.lean')
    dst = W / 'snapshot' / rel
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(REPO / rel, dst)
    rows.append('%s  %s' % (sha256(dst), rel.as_posix()))
(W / 'manifests/snapshot.sha256').write_text('\n'.join(rows) + '\n')
shutil.copyfile(REPO / 'lean-toolchain', W / 'snapshot/lean-toolchain')
leaves = sorted(m for m in graph if m.startswith(NEW_PREFIX + '.') and not any(m in ds for ds in graph.values()))
(W / 'coverage/module-imports.json').write_text(json.dumps(graph, indent=1) + '\n')
(W / 'coverage/import-roots.txt').write_text('\n'.join(leaves) + '\n')
n_new = sum(1 for m in graph if m.startswith(NEW_PREFIX + '.'))
print('modules in the closure: %d (new PlateauLastVisitSupportArcs modules %d, other modules %d) | import roots: %s' % (len(graph), n_new, len(graph) - n_new, leaves))
print('plateau north-edge-history modules in the closure: %d' % len(NORTHEDGE & set(graph)))
print('plateau all-gap-sharing modules in the closure: %d' % len(ALLGAP & set(graph)))
print('plateau first-contact-visit-count modules in the closure: %d' % len(FCVISIT & set(graph)))
print('plateau south-support-side modules in the closure: %d' % len(SOUTHSIDE & set(graph)))
print('plateau lower-row-separation modules in the closure: %d | plateau top-right-cell modules in the closure: %d' % (len(LOWERROW & set(graph)), len(TOPRIGHT & set(graph))))
print('plateau terminal-sliding modules in the closure: %d | plateau first-contact modules in the closure: %d | plateau end-strip modules in the closure: %d | plateau-reduction modules in the closure: %d | growth-clock modules in the closure: %d | closed Replay modules in the closure (names only): %s' % (len(TERMINAL & set(graph)), len(CONTACT & set(graph)), len(SEPARATION & set(graph)), len(PLATEAU & set(graph)), len(GROWTH & set(graph)), sorted(closed_in_closure)))
(W / 'coverage/closed-modules-in-closure.txt').write_text(''.join(m + '\n' for m in sorted(closed_in_closure)))
print('toolchain file:', (W / 'snapshot/lean-toolchain').read_text().strip())
for path, want in PINNED.items():
    got = sha256(path)
    print('tool %s: sha256 %s | equals the committed manifest of the reviewed audit: %s' % (path.rsplit('/', 1)[-1], got, got == want))
    assert got == want, path
pins = committed_pins()
same = [s for s in MODEL_SCRIPTS if sha256(AUD / s) == pins[s]]
print('reviewed scripts read as models: %d | with the committed manifest\'s sha256: %d' % (len(MODEL_SCRIPTS), len(same)))
assert len(same) == len(MODEL_SCRIPTS), sorted(set(MODEL_SCRIPTS) - set(same))
(W / 'manifests/tools.sha256').write_text(''.join('%s  %s\n' % (sha256(p_), p_) for p_ in PINNED) + ''.join('%s  %s\n' % (pins[s], s) for s in MODEL_SCRIPTS))
