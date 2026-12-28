"""Rebuild and replay the velocity study in an isolated Lake project."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
STUDIES = HERE.parent
NS = 'TurmiteLean.Highways.Velocity.'
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}
MODULES = 'Replay Records Depth Counting Scales Radius Limits'.split()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def audit():
    names = []
    files = [HERE/'Velocity'/(m+'.lean') for m in MODULES]
    for path in [*files, HERE/'Velocity.lean', HERE/'Applications.lean']:
        names += [NS+n for n in re.findall(r'^theorem ([\w.]+)', path.read_text(), re.M)]
    require(len(names) == len(set(names)) and NS+'velocity' in names, 'Missing or duplicate theorems')
    return names, 'import Applications\n' + ''.join(
        f'#print axioms {n}\n' for n in names)


def stage(root):
    for row in (HERE/'SHA256SUMS').read_text().splitlines():
        digest, name = row.split(maxsplit=1)
        require(sha256((HERE/name).read_bytes()).hexdigest() == digest, name)
    for file in ['lakefile.toml', 'lean-toolchain', 'lake-manifest.json']:
        shutil.copyfile(HERE/'build'/file, root/file)
    shutil.copytree(STUDIES/'coverage/TurmiteLean', root/'TurmiteLean')
    shutil.copytree(STUDIES/'short-powers/Memory', root/'TurmiteLean/Highways/Memory')
    shutil.copytree(HERE/'Velocity', root/'Velocity')
    for file in ['Velocity.lean', 'Applications.lean']:
        shutil.copyfile(HERE/file, root/file)


def check(root, packages):
    stage(root)

    def run(*args, **options):
        return subprocess.run(args, cwd=root, check=True, **options)

    version = run('lean', '--version', text=True, stdout=subprocess.PIPE).stdout.strip()
    print(version, flush=True)
    require(version.startswith('Lean (version 4.37.0,'), 'Incorrect toolchain')
    if packages:
        for dep in json.loads((root/'lake-manifest.json').read_text())['packages']:
            path = packages/dep['name']
            head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=path, text=True).strip()
            require(head == dep['rev'], 'Dependency mismatch in '+dep['name'])
            require(not subprocess.check_output(['git', 'status', '--porcelain', '-uno'], cwd=path),
                    'Modified dependency '+dep['name'])
        (root/'.lake').mkdir()
        (root/'.lake/packages').symlink_to(packages.resolve(), target_is_directory=True)
    else:
        run('lake', 'exe', 'cache', 'get')
    run('lake', 'build', 'Applications')
    names, commands = audit()
    output = run('lake', 'env', 'lean', '--stdin', text=True, input=commands,
                 stdout=subprocess.PIPE).stdout
    require(output == (HERE/'axioms.txt').read_text(), 'Axiom reports differ')
    require(len(output.splitlines()) == len(names), 'Incorrect report count')
    for name, line in zip(names, output.splitlines()):
        if line == f"'{name}' does not depend on any axioms":
            continue
        start = f"'{name}' depends on axioms: ["
        require(line.startswith(start) and line.endswith(']') and
                set(line[len(start):-1].split(', ')) <= ALLOWED, line)
    lib = root/'.lake/build/lib/lean'
    modules = sorted('.'.join(p.relative_to(lib).with_suffix('').parts) for p in lib.rglob('*.olean'))
    required = {'Velocity', 'Applications', 'TurmiteLean.Highways.WordWalker',
                'TurmiteLean.Highways.Memory.Common', 'TurmiteLean.Highways.LRLLLRRLRLL'}
    require(required.union({'Velocity.'+m for m in MODULES}) <= set(modules), 'Missing local module')
    print(f'Matched {len(names)} axiom reports. Replaying {len(modules)} modules.', flush=True)
    # Lean 4.37 scans the module search path once per argument. Use
    # project prefixes, then verify the exact reported set against disk.
    roots = sorted({m.split('.')[0] for m in modules})
    require(roots == ['Applications', 'TurmiteLean', 'Velocity'], 'Unexpected local roots')
    replay = run('lake', 'env', 'leanchecker', '--verbose', *roots,
                 text=True, stdout=subprocess.PIPE).stdout
    print(replay, end='', flush=True)
    checked = sorted(re.findall(r'^replaying (\S+)$', replay, re.M))
    require(checked == modules, 'Kernel replay module list differs from build')
    print(f'Kernel replay passed for {len(modules)} local modules.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packages', type=Path, help='trusted local .lake/packages at the pinned revisions')
    args = parser.parse_args()
    os.environ.pop('LEAN_PATH', None)
    os.environ.setdefault('LEAN_NUM_THREADS', '3')
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve(), args.packages)
