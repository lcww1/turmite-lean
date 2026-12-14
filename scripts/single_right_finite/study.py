#!/usr/bin/env python3
"""Reproduce the external search for reusable right-turn prefixes.

The checksums and cost totals here are descriptive. None authorise Lean proofs.
Run from the project root. Use --outstanding to survey the 608 open lengths.
"""
from pathlib import Path
import argparse
import csv
import io
import subprocess
import tempfile
from itertools import groupby, pairwise

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--outstanding',action='store_true')
args=parser.parse_args()
here = Path(__file__).resolve().parent
data = Path('docs/single_right_blank_data')
out = Path('docs/single_right_finite_data')
out.mkdir(exist_ok=True)
with (data/'entrances.csv').open() as f:
    rows={int(r['n']):r for r in csv.DictReader(f)}
input_csv = out/'outstanding.csv' if args.outstanding else data/'remaining.csv'
output_csv = out/'outstanding-prefixes.csv' if args.outstanding else out/'prefixes.csv'
with input_csv.open() as f:
    counts={int(r['n']):int(r['completed_rights']) for r in csv.DictReader(f)}
assert len(counts) == (608 if args.outstanding else 653) and list(counts)==sorted(counts)
pairs=list(pairwise(counts))
request=''.join(f'{a} {counts[a]} {b} {counts[b]}\n' for a,b in pairs)
Path('.lake').mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir='.lake') as temp:
    exe=Path(temp)/'scan'
    subprocess.run(['c++','-std=c++17','-Wall','-Wextra','-O3',here/'scan.cpp','-o',exe],check=True)
    text=subprocess.check_output(['nice','-n','15',exe],input=request,text=True)

hits=[]
lcp=[]
for (a,b),fields in zip(pairs,csv.DictReader(io.StringIO(text)),strict=True):
    v={k:int(x) for k,x in fields.items()}
    assert (a,b)==(v['lo'],v['hi'])
    assert v['cap']==min(counts[a],counts[b])
    assert 0 <= v['common'] <= v['cap']
    # A shorter active trajectory never disappears inside a longer common
    # prefix on this dataset. The simple path-cost calculation uses this.
    if v['common']==v['cap']:
        assert v['through_pending'] and counts[a]==counts[b]
        for n,name in ((a,'clock_lo'),(b,'clock_hi')):
            expected=[int(rows[n][k]) for k in ('step','x','y','heading')]
            assert expected==[v[name],v['x'],v['y'],v['h']]
        hits.append((a,b))
    else:
        assert not v['through_pending']
    lcp.append(v['common'])

# At depth j an edge is active if its full prefixes agree through j.
# A connected component of k active lengths shares k-1 edges. Keeping
# two endpoints saves k-2 visits for k>=2, one per adjacent pair of edges.
total=sum(counts.values())
saved_one=sum(lcp)
saved_two=sum(min(a,b) for a,b in pairwise(lcp))
check_one=check_two=0
old=0
for j in sorted(set(lcp)):
    if j==0: continue
    for active,items in groupby(t>=j for t in lcp):
        if active:
            size=sum(1 for _ in items)
            check_one+=size*(j-old)
            check_two+=(size-1)*(j-old)
    old=j
assert (saved_one,saved_two)==(check_one,check_two)
output_csv.write_text(text)
print(f'{len(pairs)} neighbouring pairs, {len(hits)} agree through the pending right')
print('Complete adjacent pairs',hits)
print('Recorded completed rights',total)
print('Ideal single representative savings',saved_one,f'{100*saved_one/total:.3f}%')
print('Ideal two-endpoint savings',saved_two,f'{100*saved_two/total:.3f}%')
print('These are counts of transitions before joining, guard and checkpoint costs.')
