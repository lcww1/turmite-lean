"""Step 8 (added after the seven steps; it changes nothing they produced). Classification of the export's records by
DEFINING MODULE: Lean lists every constant of the fresh objects that a TurmiteLean module defines, with that module;
each record of the focused export is then placed as: defined by one of the new PlateauLastVisitSupportArcs modules / by
one of the two plateau north-edge-history modules /
one of the two plateau all-gap-sharing modules /
one of the two plateau first-contact-visit-count modules /
one of the two plateau south-support-side modules /
the plateau lower-row-separation module / the plateau top-right-cell module /
one of the four plateau terminal-sliding modules / by one of the four plateau first-contact modules / by one of the three plateau end-strip modules / by one of the three plateau-reduction modules / by one of the nine
growth-clock modules / by another module of this project / by no project module (Lean's core library). Step 5's
summary splits the non-new records by NAME prefix instead, which counts project constants with private names as
external; this step gives the exact split. Writes coverage/defining-modules-summary.json and
coverage/defining-modules-of-export.tsv."""
import collections, json, shutil, sys
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from common import *

here = pathlib.Path(__file__).resolve().parent
shutil.copyfile(here / 'DefiningModules.lean', W / 'coverage/DefiningModules.lean')
roots = (W / 'coverage/import-roots.txt').read_text().split()
rc = run('defining-modules', [LEAN, '-j1', '--run', W / 'coverage/DefiningModules.lean', *roots], W, env_pinned(W / 'olean'),
         stdout_path=W / 'coverage/project-constants.ndjson', limit=900)
assert rc == 0, 'listing failed'
module_of = {}
for l in (W / 'coverage/project-constants.ndjson').read_text().splitlines():
    n, m = json.loads(l)
    assert n not in module_of
    module_of[n] = m
cls = collections.Counter(); priv = collections.Counter(); bymod = collections.Counter(); rows = []
for l in (W / 'coverage/focused-records.ndjson').read_text().splitlines():
    n = json.loads(l)['name']
    m = module_of.get(n)
    if m is None:
        c = 'Lean core library'
    elif m.startswith(NEW_PREFIX + '.'):
        c = 'new PlateauLastVisitSupportArcs modules'
    elif m in NORTHEDGE:
        c = 'plateau north-edge-history modules'
    elif m in ALLGAP:
        c = 'plateau all-gap-sharing modules'
    elif m in FCVISIT:
        c = 'plateau first-contact-visit-count modules'
    elif m in SOUTHSIDE:
        c = 'plateau south-support-side modules'
    elif m in LOWERROW:
        c = 'plateau lower-row-separation module'
    elif m in TOPRIGHT:
        c = 'plateau top-right-cell module'
    elif m in TERMINAL:
        c = 'plateau terminal-sliding modules'
    elif m in CONTACT:
        c = 'plateau first-contact modules'
    elif m in SEPARATION:
        c = 'plateau end-strip modules'
    elif m in PLATEAU:
        c = 'plateau-reduction modules'
    elif m in GROWTH:
        c = 'growth-clock modules'
    else:
        c = 'other modules of this project'
    cls[c] += 1
    if n.startswith('_private.'):
        priv[c] += 1
    if m is not None:
        bymod[m] += 1
    rows.append((n, m or '', c))
foreign = sorted(n for n, m, c in rows if c == 'Lean core library' and (n.startswith('TurmiteLean.') or n.startswith('_private.TurmiteLean.')))
odd = sorted((n, m) for n, m, c in rows if m and not (n.startswith('TurmiteLean.') or n.startswith('_private.TurmiteLean.')))
summary = dict(records=len(rows), by_defining_module=dict(cls), private_names=dict(priv),
               project_modules_with_records=len(bymod), project_constants_listed=len(module_of),
               turmite_named_but_no_project_module=foreign, project_defined_but_not_turmite_named=odd)
(W / 'coverage/defining-modules-summary.json').write_text(json.dumps(summary, indent=1) + '\n')
(W / 'coverage/defining-modules-of-export.tsv').write_text('name\tdefining module\tclass\n' + ''.join('%s\t%s\t%s\n' % r for r in sorted(rows)))
print(json.dumps(summary, indent=1)[:1800])
print('records per growth-clock module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(GROWTH) if bymod[m]})
print('records per plateau-reduction module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(PLATEAU) if bymod[m]})
print('records per plateau end-strip module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(SEPARATION) if bymod[m]})
print('records per plateau first-contact module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(CONTACT) if bymod[m]})
print('records per plateau north-edge-history module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(NORTHEDGE) if bymod[m]})
print('records per plateau all-gap-sharing module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(ALLGAP) if bymod[m]})
print('records per plateau first-contact-visit-count module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(FCVISIT) if bymod[m]})
print('records per plateau south-support-side module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(SOUTHSIDE) if bymod[m]})
print('records per plateau lower-row-separation module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(LOWERROW) if bymod[m]})
print('records per plateau top-right-cell module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(TOPRIGHT) if bymod[m]})
print('records per plateau terminal-sliding module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(TERMINAL) if bymod[m]})
print('records per new module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(bymod) if m.startswith(NEW_PREFIX + '.')})
