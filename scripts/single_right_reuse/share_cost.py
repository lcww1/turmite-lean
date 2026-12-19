"""Cost of the 63/64 example with and without a shared winner choice.

Use the same two proposed grid literals and compare clock/guard tests.
Rejoin.lean proves reachability separately. This timing has no proof role.
"""
import argparse
import csv
import os
from pathlib import Path
import resource
import statistics
import subprocess
import tempfile
import time

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()
prefix='TurmiteLean.Highways.SingleRight'
subprocess.run(['lake','build',f'{prefix}.Shared'],check=True)
environment=os.environ.copy()

def literal(path):
    lines=path.read_text().splitlines()
    x,y,h,t,n,b=map(int,lines[0].split())
    rows=[]
    for line in lines[1:]:
        v=0
        for w in line.split():
            v=(v<<60)+int(w)
        rows.append(v)
    assert len(rows)==n and h==1 and x==257 and y==-4
    return f'⟨{x},{y},.east,{rows[b]},{rows[b+1]},{rows[:b][::-1]},{rows[b+2:]},{t},true⟩'

rows=[]
with tempfile.TemporaryDirectory(dir='.lake') as d:
    base=Path(d)
    exe=base/'propose'
    subprocess.run(['c++','-O3','-std=c++17','scripts/single_right_classification/finite.cpp',
                    '-o',exe],check=True)
    inputs=base/'LocalInputs.lean'
    body=f'''import {prefix}.Shared
open {prefix}.KernelMachine
open Quick
set_option maxRecDepth 200000
set_option maxHeartbeats 0
'''
    for n,t in [(63,4918993),(64,4997221)]:
        subprocess.run([exe,base,str(n),'256','600','75827','73931'],check=True,
                       stdout=subprocess.DEVNULL)
        g=literal(base/'1.txt')
        assert g.endswith(f',{t},true⟩')
        body+=f'def g{n} : Grid := {g}\n'
    body+='''
def clocks (x y : Grid) := decide (x.clock = 5051553 ∧ y.clock = 5131889)
def goal (x y : Grid) := x.ok && y.ok && clocks x y
'''
    inputs.write_text(body)
    subprocess.run(['lake','env','lean','-o',base/'LocalInputs.olean',inputs],check=True)
    environment['LEAN_PATH']=str(base)+os.pathsep+subprocess.check_output(
        ['lake','env','printenv','LEAN_PATH'],text=True).strip()
    patterns=[
        ('control','true'),
        ('original','goal (iterate 61 1896 g63) (iterate 62 1896 g64)'),
        ('shared','Shared.check 61 62 clocks 1896 g63 g64'),
        ('fast','goal (fast 61 1896 g63) (fast 62 1896 g64)')]
    bench=base/'Query.lean'
    repetitions=4
    for trial in range(4):
        for name,expr in patterns[trial:]+patterns[:trial]:
            bench.write_text(f'''import LocalInputs
open {prefix}.KernelMachine
open Quick
set_option maxRecDepth 200000
set_option maxHeartbeats 0
''' + ''.join(f'theorem q{i} : {expr} = true := by decide +kernel\n'
              for i in range(repetitions)))
            before=resource.getrusage(resource.RUSAGE_CHILDREN)
            start=time.monotonic()
            subprocess.run(['nice','-n','15','lean',bench],env=environment,check=True)
            elapsed=time.monotonic()-start
            after=resource.getrusage(resource.RUSAGE_CHILDREN)
            cpu=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime
            rows.append([trial,name,repetitions,round(elapsed,3),round(cpu,3)])
            print(*rows[-1],flush=True)
with args.output.open('w',newline='') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['trial','method','repeats','elapsed_s','cpu_s'])
    w.writerows(rows)
for name,_ in patterns:
    print(name,statistics.median(row[3] for row in rows if row[1]==name))
