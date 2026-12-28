"""Exploratory sensitivity to dropping a single matched 2^32-move window."""
from pathlib import Path
from collections import defaultdict
import csv,sys
root=Path(sys.argv[1])
words='LLLRR LLRRL LRRLL RRLLL RLLLR'.split()
data=defaultdict(lambda:[[0]*5 for j in range(64)])
total={}
for row in csv.DictReader((root/'layer_counts.csv').open()):
    r=int(row['layer'])
    if row['mode']=='fixed':
        j=int(row['start'])>>32
        data[r][j]=[int(row[w]) for w in words]
    if row['mode']=='power' and int(row['end'])==2**38:
        total[r]=[int(row[w]) for w in words]
def spread(z):
    return (max(z)-min(z))/min(z) if min(z)>0 else None
def fails(x):
    return max(x)*100>min(x)*101
out=[]
first=[99]*64
for r,v in sorted(total.items()):
    x=data[r]
    assert [sum(col) for col in zip(*x)]==v
    rest=[[a-b for a,b in zip(v,m)] for m in x]
    for i,z in enumerate(rest):
        if fails(z):first[i]=min(first[i],r)
    a=[spread(z) for z in rest]
    out.append([r,spread(v),sum(map(fails,rest)),min(a) if None not in a else '',max(a) if None not in a else '',*[sum(c>0 for c in col) for col in zip(*x)]])
with (root/'sensitivity.csv').open('w') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['layer','spread','omissionsOver1pct','minSpread','maxSpread',*words])
    w.writerows(out)
print('First layer over 1% after each omission',[(j,first.count(j)) for j in sorted(set(first))])
print('First layer over 1% in all 64 omissions',next(r[0] for r in out if r[2]==64))
for j in (22,23,26,30,40):print('Sensitivity',out[j])
