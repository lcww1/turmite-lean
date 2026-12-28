"""Build the study against the pinned Miller checkout and audit its proofs."""
import argparse
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
STUDIES = HERE.parent
BASE = runpy.run_path(str(STUDIES/'lllrr/check.py'))
DEPENDENCIES = [
    (STUDIES/'llrrl/study', 'PhaseOne Rings Density Board'),
    (STUDIES/'llrrl-layers/src', 'Uniform Collar LayerTest'),
    (STUDIES/'layer-visits/src', 'Exterior Diagonals Lower Thin Equivalent'),
]
SOURCES = 'Record Threshold Range Witness Link Sweep Approach Forward Audit'


def audit(report):
    names = re.findall(r'^#print axioms (\w+)$', (HERE/'Audit.lean').read_text(), re.M)
    if not names or len(set(names)) != len(names) or len(report.splitlines()) != len(names):
        raise ValueError('Incomplete axiom audit')
    if report != (HERE/'axioms.txt').read_bytes():
        raise ValueError('Unexpected axiom report')
    for name, line in zip(names, report.decode().splitlines()):
        prefix = f"'TurmiteLean.Highways.PhaseOne.{name}' depends on axioms: ["
        if not line.startswith(prefix) or not line.endswith(']') or not set(
                line[len(prefix):-1].split(', ')) <= BASE['ALLOWED']:
            raise ValueError(line)
    print(f'Matched {len(names)} standard axiom reports.', flush=True)


def replay(miller, lib):
    BASE['check'](miller, lib)
    env = dict(os.environ, LEAN_PATH=str(lib))
    modules = []
    for folder, group in DEPENDENCIES + [(HERE, SOURCES)]:
        for name in group.split():
            print(f'Compiling {name}', flush=True)
            output = BASE['run'](miller, 'lake', 'env', 'lean', '-s65536', '-R', str(folder),
                                 '-o', str(lib/(name+'.olean')), str(folder/(name+'.lean')),
                                 env=env, capture=True)
            if name == 'Audit':
                audit(output)
            elif output:
                raise ValueError(output.decode())
            modules.append(name)
    BASE['run'](miller, 'lake', 'env', 'leanchecker', *modules, env=env)
    print('Kernel replay passed for', ', '.join(modules), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--built', type=Path, help='reuse a clean, previously built pinned Miller checkout')
    args = parser.parse_args()
    subprocess.run([sys.executable, '-B', HERE/'verify.py'], check=True)
    os.environ.setdefault('LEAN_NUM_THREADS', '3')
    os.environ.pop('LEAN_PATH', None)
    if BASE['PIN'] != '281f753996d91165139c4d9750fe4defdf0fe660':
        raise ValueError('Unexpected Miller revision')
    with tempfile.TemporaryDirectory() as td:
        work = Path(td).resolve()
        root = args.built.resolve() if args.built else work/'miller'
        BASE['upstream'](root, bool(args.built))
        replay(root, BASE['local'](work/'local', root))
