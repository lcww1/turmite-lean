"""Step 2. Fresh build of the snapshot closure with the pinned Lean, ONE compiler at a time at low priority, each
module as `lean -j1 -R . -o <olean> <source>` in the snapshot (the reviewed build.py's command), with only the
freshly built objects in LEAN_PATH."""
import json, sys
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from common import *

deps = json.loads((W / 'coverage/module-imports.json').read_text())
out = W / 'olean'
(W / 'logs/modules').mkdir(exist_ok=True)
env = env_pinned(out)
done, lines = set(), []
t0 = time.time()
while deps:
    ready = sorted(m for m in deps if done.issuperset(deps[m]))
    assert ready, 'cyclic imports'
    for name in ready:
        src = pathlib.Path(*name.split('.')).with_suffix('.lean')
        obj = out / src.with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        t = time.monotonic()
        with open(W / 'logs/modules' / (name + '.log'), 'w') as f:
            p = subprocess.run(['/usr/bin/nice', '-n', '19', '/usr/bin/time', '-l', '-o', str(W / 'logs/modules' / (name + '.time')),
                                str(LEAN), '-j1', '-R', '.', '-o', str(obj), str(src)], env=env, cwd=str(W / 'snapshot'),
                               stdout=f, stderr=subprocess.STDOUT, timeout=1800)
        line = '%d %.3f %s' % (p.returncode, time.monotonic() - t, name)
        print(line, flush=True)
        lines.append(line)
        if p.returncode:
            (W / 'logs/project-build.stdout').write_text('\n'.join(lines) + '\n')
            raise SystemExit('build failed: ' + name)
        done.add(name)
        del deps[name]
(W / 'logs/project-build.stdout').write_text('\n'.join(lines) + '\n')
rows = ['%s  %s' % (sha256(p), p.relative_to(W).as_posix()) for p in sorted(out.rglob('*.olean'))]
(W / 'manifests/oleans.sha256').write_text('\n'.join(rows) + '\n')
print('built %d modules in %.1f s; objects: %d' % (len(lines), time.time() - t0, len(rows)))
