#!/usr/bin/env python3
"""Rebuild the next 24 individual proofs or select a length from the 608."""
import argparse
import csv
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
helpers = here.parent/'single_right_classification'
prefix = 'TurmiteLean.Highways.SingleRight'
data = Path('docs/single_right_finite_data')
rows = list(csv.DictReader((data/'outstanding.csv').open()))
short = sorted((int(r['completed_rights']),int(r['n'])) for r in rows
               if int(r['completed_rights'])<12000000 or int(r['n'])==12)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--jobs', type=int, default=3)
parser.add_argument('--logs', type=Path, required=True)
parser.add_argument('--prepare-only',action='store_true')
parser.add_argument('--length',type=int,action='append',
                    help='one or more lengths from the input list (default is the batch)')
args = parser.parse_args()
args.logs.mkdir(exist_ok=True,parents=True)
assert len(short) == 24
if args.length:
    table = {int(r['n']):int(r['completed_rights']) for r in rows}
    if any(n not in table for n in args.length):
        parser.error("length outside the input list")
    short = [(table[n],n) for n in dict.fromkeys(args.length)]
def run(*cmd):
    subprocess.run(cmd,check=True)
def python(script,*cmd):
    run(sys.executable,'-B',helpers/script,*cmd)
def margins(r):
    x,y,h,x0,x1,y0,y1 = (int(r[k]) for k in ['x','y','h','xmin','xmax','ymin','ymax'])
    offset = 2-x0
    width = max(offset+x1+4,2*max(-y0,y1)+8)
    # The first-family frame's north is clockwise from the incoming head.
    vertical = [y-y0,y-y0+6,y1-y,y1-y+6][h]
    horizontal = [x1-x+7,x+offset+1,x+offset+7,x1-x+1][h]
    return str(width), str(offset), str(max(8,min(vertical,horizontal)+1)), horizontal<vertical

# A cheap scout proposes margins. Lean will check both directions of the cover.
scout = args.logs/'scan'
run('c++','-O3','-std=c++17',here.parent/'single_right_finite'/'scan.cpp','-o',scout)
request=''.join(f'{n} {count} {n} {count}\n' for count,n in short)
lines=subprocess.check_output(['nice','-n','15',scout],input=request,text=True).splitlines()
for (count,n),r in zip(short,csv.DictReader(lines),strict=True):
    assert int(r['lo'])==n and int(r['common'])==count
    width,off,span,hor=margins(r)
    python('finite.py',str(n),'--quick','--grid',width,off,span,*(['--horizontal'] if hor else []))
    if args.prepare_only: continue
    python('batch.py','--finite',str(n),'--jobs',str(args.jobs),'--logs',args.logs/str(n))
    run('nice','-n','15','lake','build',f'{prefix}.Checked{n}')
    run('lake','build')
    print(f'Closed {n}',flush=True)
