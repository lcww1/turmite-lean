"""Step 3. Inventory of the constants defined by the new modules (Lean reads the fresh objects) and selection of the
export roots: every SAFE constant of the new modules. Partial or unsafe constants are listed, never exported; a safe
constant that uses one stops the audit (the reviewed select_roots.py's checks)."""
import json, shutil, sys
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from common import *

here = pathlib.Path(__file__).resolve().parent
shutil.copyfile(here / 'Inventory.lean', W / 'coverage/Inventory.lean')
roots = (W / 'coverage/import-roots.txt').read_text().split()
rc = run('inventory', [LEAN, '-j1', '--run', W / 'coverage/Inventory.lean', *roots], W, env_pinned(W / 'olean'),
         stdout_path=W / 'coverage/source-declarations.ndjson', limit=900)
assert rc == 0, 'inventory failed'
rows = [json.loads(l) for l in (W / 'coverage/source-declarations.ndjson').read_text().splitlines()]
safe = {n for n, _, _, s, _ in rows if s == 'safe'}
other = {n for n, _, _, s, _ in rows if s != 'safe'}
assert len(safe) + len(other) == len(rows) == len({r[0] for r in rows})
assert all(n.endswith('._unsafe_rec') and k == 'def' and s == 'partial' for n, _, k, s, _ in rows if s != 'safe'), 'unexpected non-safe constant'
uses = [(n, sorted(other.intersection(ds))) for n, m, k, s, ds in rows if s == 'safe' and other.intersection(ds)]
assert not uses, uses
(W / 'coverage/focused-roots.txt').write_text('\n'.join(sorted(safe)) + '\n')
(W / 'coverage/compiler-helpers.tsv').write_text('name\tmodule\tkind\tsafety\n' + ''.join('\t'.join(x[:4]) + '\n' for x in sorted(rows) if x[0] in other))
import collections
kinds = collections.Counter(k for n, m, k, s, ds in rows if s == 'safe')
mods = collections.Counter(m for n, m, k, s, ds in rows)
priv = sum(1 for n in safe if n.startswith('_private.'))
print('constants defined by the new modules: %d | safe %d (private %d) | partial helpers %d' % (len(rows), len(safe), priv, len(other)))
print('safe constants by kind:', dict(kinds))
print('constants by module:', dict(sorted(mods.items())))
