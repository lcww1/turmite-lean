#!/usr/bin/env python3
"""Propose parallel interval jobs, then check them with bounded Lake concurrency."""
import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import time

base = Path('TurmiteLean/Highways/SingleRight')
prefix = 'TurmiteLean.Highways.SingleRight'
here = Path(__file__).resolve().parent
data = Path('docs/single_right_blank_data')
# First length maps to last length, initial column and strip length.
blocks = {293:(294,256,16), 492:(493,488,36), 507:(508,528,192),
          494:(496,488,36), 533:(535,480,160), 558:(562,528,72), 574:(580,464,116)}
stride = 786432
with (data/'entrances.csv').open() as f:
    rows = {int(r['n']):r for r in csv.DictReader(f)}
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('lo',type=int,choices=blocks)
parser.add_argument('--logs',required=True,type=Path)
parser.add_argument('--jobs',type=int,default=3)
parser.add_argument('--prepare-only',action='store_true')
args=parser.parse_args()
if args.jobs<1: parser.error('positive jobs required')
lo = args.lo
hi,offset,span = blocks[lo]
d = hi-lo
r = rows[lo]
count = int(r['completed_rights'])
folder = f'Range{lo}'
out = base/folder
out.mkdir(exist_ok=True)
args.logs.mkdir(exist_ok=True,parents=True)
scratch = Path('.lake/interval-input')/str(lo)
scratch.mkdir(exist_ok=True,parents=True)

def write(path,text):
    if path.exists():
        if path.read_text()!=text:
            raise ValueError(f'Different existing source {path}')
        return
    path.write_text(text)

def line(key):
    first = int(r[key])
    diff = int(rows[lo+1][key])-first
    if not all(int(rows[n][key])==first+diff*(n-lo) for n in range(lo,hi+1)):
        raise ValueError(f'{key} is not affine here')
    if diff<0: raise ValueError(f'negative slope in {key}')
    return str(first) if diff==0 else f'{first}+j' if diff==1 else f'{first}+{diff}*j'

for key in ['completed_rights','x','y','heading','dx','dy']:
    assert all(rows[n][key]==r[key] for n in range(lo,hi+1))
north=['east','south','west','north'][int(r['heading'])]
shape=','.join(line(k) for k in 'abcABC')
config=f'''import {prefix}.IntervalFamily

namespace {prefix}.Blank.Range{lo}

open KernelMachine.Interval

def profile : Family where
  m := {lo-2}
  width := {d}
  frame := ⟨({r["x"]},{r["y"]}),.{north}⟩
  clock := fun j => {line("step")}
  shape := fun j => ⟨{shape},by omega,by omega,by omega⟩

set_option maxHeartbeats 5000000 in
theorem good : profile.check = true := by decide +kernel

end {prefix}.Blank.Range{lo}
'''
write(out/'Profile.lean',config)
exe = scratch/'propose'
subprocess.run(['c++','-std=c++17','-O3',here.parent/'single_right_classification/finite.cpp','-o',exe],check=True)
for n in (lo,hi):
    dest=scratch/str(n)
    dest.mkdir(exist_ok=True)
    got=subprocess.check_output([exe,dest,str(n),str(offset),'1600',str(count),str(stride)],text=True).split()
    if got[:4] != [rows[n][key] for key in ('step','x','y','heading')]:
        raise ValueError(f'wrong proposal endpoint for {n}')
targets=[]
for i,start in enumerate(range(0,count,stride)):
    part=f'Part{i:03}'
    name=f'srRange{lo}p{i}'
    size=min(stride,count-start)
    if i:
        cmd=(f'#interval_files {name} {lo-2} {hi-2} "{scratch}/{lo}/{i}.txt" '
             f'"{scratch}/{hi}/{i}.txt" 1024 {size}')
    else:
        cmd=f'#interval_part {name} {lo-2} {hi-2} {offset} 0 1024 {size}'
    write(out/f'{part}.lean',f'''import {prefix}.PairFiles

/- Two endpoint grids, {start} to {start+size} completed rights. -/
set_option maxHeartbeats 0
set_option maxRecDepth 200000
{cmd}
''')
    targets.append(f'{prefix}.{folder}.{part}')

imports='\n'.join('import '+t for t in targets)
write(base/f'Block{lo}.lean',f'''import {prefix}.IntervalSummary
import {prefix}.{folder}.Profile
{imports}

set_option maxHeartbeats 0
set_option maxRecDepth 200000

#join_intervals srRange{lo} srRange{lo}p {len(targets)}

namespace {prefix}.Blank

open KernelMachine.Interval Range{lo}

private theorem accepted{lo} {{s : Pair}} (h : many profile.m (profile.m+profile.width) {count} (KernelMachine.Interval.origin {offset}) = s)
    (ok : profile.accept {offset} {span} s = true) :
    profile.Summary {offset} {count} ∧
    ∀ j : Nat, j ≤ {d} → Highway (fun i => orbit (word ({lo-2}+j)) ({line("step")}+i))
      (56*({lo-2}+j+2)-52) ({r["dx"]},{r["dy"]}) :=
  ⟨profile.summary {offset} {span} {count} (by decide) h ok,
    profile.confirm {offset} {span} {count} (by decide) good h ok⟩

theorem certificate{lo} :
    profile.Summary {offset} {count} ∧
    ∀ j : Nat, j ≤ {d} → Highway (fun i => orbit (word ({lo-2}+j)) ({line("step")}+i))
      (56*({lo-2}+j+2)-52) ({r["dx"]},{r["dy"]}) :=
  accepted{lo} srRange{lo} (by decide +kernel)

theorem block{lo} (j : Nat) (le : j ≤ {d}) :
    Highway (fun i => orbit (word ({lo-2}+j)) ({line("step")}+i))
      (56*({lo-2}+j+2)-52) ({r["dx"]},{r["dy"]}) :=
  certificate{lo}.2 j le

theorem range{lo} (n : Nat) (l : {lo} ≤ n) (u : n ≤ {hi}) :
    Compression.HasPeriod (n-2) (56*n-52) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show {lo}+j-2 = {lo-2}+j by omega,show {lo}+j = {lo-2}+j+2 by omega]
  exact ⟨_,_,block{lo} j (by omega)⟩

end {prefix}.Blank
''')

def build(target):
    log=args.logs/(target.rsplit('.',1)[-1]+'.log')
    start=time.monotonic()
    with log.open('w') as stream:
        proc=subprocess.run(['nice','-n','15','lake','build',target],stdout=stream,stderr=subprocess.STDOUT)
    print(time.strftime('%T'),target,round(time.monotonic()-start),proc.returncode,flush=True)
    if proc.returncode: raise RuntimeError(str(log))

build(f'{prefix}.PairFiles')
build(f'{prefix}.{folder}.Profile')
subprocess.run(['lake','build'],check=True)
if args.prepare_only: raise SystemExit
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    tasks = []
    for target in targets:
        if len(tasks)>=args.jobs: tasks.pop(0).result()
        tasks.append(pool.submit(build,target))
    for t in tasks: t.result()
build(f'{prefix}.Block{lo}')
subprocess.run(['lake','build'],check=True)
