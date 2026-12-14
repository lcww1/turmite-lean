#!/usr/bin/env python3
"""Prepare kernel proof requests. The input generator supplies no proof."""
import argparse
import csv
import re
import subprocess
from pathlib import Path

BASE = Path('TurmiteLean/Highways/SingleRight')
PREFIX = 'TurmiteLean.Highways.SingleRight'
HERE = Path(__file__).resolve().parent
STRIDE = 983040
# width, horizontal offset, protected strip span
SIZES = {143: (1800,624,80), 283: (1872,832,92), 13: (192,40,12)}


def write(path, body):
    if path.is_file():
        if path.read_text()!=body:
            raise ValueError(f'Refusing to overwrite different source {path}')
        return
    path.write_text(body)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('--stride', type=int, default=STRIDE)
    parser.add_argument('--sources-only', action='store_true')
    parser.add_argument('--grid',type=int,nargs=3,metavar=('WIDTH','OFFSET','SPAN'))
    parser.add_argument('--horizontal',action='store_true')
    parser.add_argument('--quick', action='store_true', help='use the verified three-corner checker')
    args = parser.parse_args()
    chunks, command, chunk, join = (('QuickChunks', 'quick_part', 8192, 'QuickChunks')
                                     if args.quick else
                                    ('FiniteChunks', 'finite_part', 2048, 'JoinFinite'))
    n = args.n
    stride = args.stride
    if not 7 <= n <= 689 or stride <= 0:
        parser.error('Require 7..689 and a positive segment size')
    with open('docs/single_right_blank_data/entrances.csv') as f:
        row = next(r for r in csv.DictReader(f) if int(r['n'])==n)
    count = int(row['completed_rights'])
    width, off, span = args.grid or SIZES.get(n,(8192,4096,8200))
    if not (0 < off < width <= 20000 and span >= 0):
        parser.error('Invalid grid dimensions')
    horizontal = args.horizontal or n in (143,283)
    folder = f'Finite{n}'
    parts = BASE/folder
    parts.mkdir(exist_ok=True)
    inputs = Path('.lake/finite-input')/str(n)
    if not args.sources_only:
        inputs.mkdir(exist_ok=True, parents=True)
        exe = inputs/'propose'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'finite.cpp'),'-o',exe],check=True)
        result = subprocess.check_output([exe,inputs,str(n),str(off),str(width),str(count),str(stride)],
                                         text=True).split()
        if result[:4] != [row[k] for k in ('step','x','y','heading')]:
            raise RuntimeError('Wrong physical endpoint')
    names = []
    imports = []
    for i, start in enumerate(range(0,count,stride)):
        size = min(count-start,stride)
        part = f'Part{i:03}'
        path = str(inputs/f'{i}.txt') if i else ''
        name = f'srFinite{n}p{i}'
        imports.append(f'import {PREFIX}.{folder}.{part}')
        names.append(name)
        write(parts/f'{part}.lean',f'''import {PREFIX}.{chunks}

/- Entire grid, from {start} to {start+size} completed right turns. -/
set_option maxHeartbeats 0
set_option maxRecDepth 200000

#{command} {name} {n-2} {off} "{path}" {chunk} {size}
''')
    if n in (65,143,283):
        reading = f'Compression.Ledger.row{n}'
        definition = ''
    else:
        ledger = (BASE/'Ledger.lean').read_text()
        item = re.search(rf"⟨{n},{row['step']},⟨[^\n]+?\),?⟩",ledger)
        if not item or not item.group().endswith(f"({row['dx']},{row['dy']})⟩"):
            raise ValueError('Missing ledger row')
        definition = f'def reading : Compression.Reading :=\n  {item.group()}\n\n'
        reading = 'reading'
    module = 'Horizontal' if horizontal else 'Observe'
    confirm = 'Horizontal.confirm' if horizontal else 'confirm'
    if args.quick:
        joint = f'srWhole{n}'
        join_code = f'#join_quick {joint} srFinite{n}p {len(names)} {off}'
    elif len(names)>1:
        joint = f'srWhole{n}'
        join_code = f'#join_finite {joint} srFinite{n}p {len(names)}'
    else:
        joint = names[0]
        join_code = ''
    write(BASE/f'Checked{n}.lean',
        f'import {PREFIX}.{join}\nimport {PREFIX}.Ledger\nimport {PREFIX}.{module}\n'+'\n'.join(imports)+f'''

set_option maxRecDepth 200000
set_option maxHeartbeats 0

{join_code}

namespace {PREFIX}.Blank.Checked{n}

open KernelMachine

{definition}theorem recorded : {reading}.Recorded := by
  have joined := {joint}
  exact {confirm} {reading} {off} {span} {count} (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word {n-2}) ({row['step']}+i)) {row['period']} ({row['dx']},{row['dy']}) :=
  ({reading}.sound (by decide +kernel) recorded).2

end {PREFIX}.Blank.Checked{n}
''')
    print(f'{n}: {len(names)} proof requests, {count} right turns')


if __name__ == '__main__':
    main()
