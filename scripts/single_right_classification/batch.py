#!/usr/bin/env python3
"""Build Lean replay modules with bounded parallelism. Reuses Lake's cache."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument('--jobs', type=int, default=3)
parser.add_argument('--start', type=int, default=0)
parser.add_argument('--stop', type=int)
parser.add_argument('--finite', type=int)
parser.add_argument('--logs', type=Path, required=True)
args = parser.parse_args()
args.logs.mkdir(exist_ok=True, parents=True)
folder = f'Finite{args.finite}' if args.finite else 'AffineReplay'
width = 3 if args.finite else 2
count = len(list((Path('TurmiteLean/Highways/SingleRight')/folder).glob('Part*.lean')))
if args.stop is None:
    args.stop = count
if not (0 <= args.start < args.stop <= count and 0 < args.jobs):
    parser.error('require 0 <= start < stop <= number of parts and positive jobs')
inputs = Path('.lake/finite-input')/str(args.finite) if args.finite else Path('.lake/affine-input')
if count > 1 and not (inputs/f'{count-1}.txt').exists():
    parser.error('generate the input files first')

def build(i):
    target = f'TurmiteLean.Highways.SingleRight.{folder}.Part{i:0{width}d}'
    log = args.logs / f'part{i:02}.log'
    start = time.monotonic()
    with log.open('w') as f:
        result = subprocess.run(['nice','-n','15','lake','build',target],
                                stdout=f, stderr=subprocess.STDOUT)
    print(time.strftime('%T'), i, round(time.monotonic()-start), result.returncode, flush=True)
    if result.returncode:
        raise RuntimeError(str(log))

# Limit outstanding tasks as well as worker count so failures stop new jobs.
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    tasks = []
    for i in range(args.start, args.stop):
        if len(tasks) >= args.jobs:
            tasks.pop(0).result()
        tasks.append(pool.submit(build,i))
    for task in tasks:
        task.result()
subprocess.run(['lake','build'], check=True)
