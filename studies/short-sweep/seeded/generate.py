"""Translate finite rows to transparent Lean data. No proof objects are trusted here."""
import json
from pathlib import Path
BASE=Path(__file__).resolve().parent
nodes,edges=json.loads((BASE/'graph.json').read_text())
EAST=[0,1,0,-1]
HEAD="NESW"
DN=[1,1,-1,-1]

def symbolic_row(i,y,origin,threshold):
    a,b,delta,raw=edges[i]
    pieces=[]
    p=[]
    def tag(x,d):
        return y,origin+x,d,bool(threshold is not None and x>threshold)
    for x,d,g in raw:
        pos=tag(x,d)
        p.append((pos,(g-d)%4==1))
        if g>1:
            pieces.append(p)
            p=[]
    if i==0:p.append(((0,-2,2,False),None));pieces.append(p);p=[]
    assert p==[]
    return pieces

def finish(s):
    (h,x,d,m),right=s
    if right is None:return h,x,d,m
    g=(d+1 if right else d-1)%4
    return h+DN[g],x+EAST[g],g,m

def low(row):return [(p[0][0],finish(p[-1]))for p in row]
def high(row):return [(finish(a),b[0])for p in row for a,b in zip(p,p[1:])]

def translated(ports,dy,dl,dr,fixed=False):
    return [tuple((y+dy,x+(dr if moving else dl),d,moving and not fixed)
            for y,x,d,moving in pair)for pair in ports]

def boolean(x):return 'true' if x else 'false'
def pin(p):
    h,x,d,m=p
    return f'⟨⟨{h},{x},{HEAD[d]}⟩,{boolean(m)}⟩'
def ports(u):return '[\n  '+',\n  '.join(f'({pin(p)},{pin(q)})' for p,q in u)+']'

def part(piece):
    (p,t),*rest=piece
    if t is None:
        assert not rest
        return f'.halt {pin(p)}'
    if not rest:return f'.last {pin(p)} {boolean(t)}'
    return f'.more {pin(p)} {boolean(t)} ({part(rest)})'

def layer(row):return '[\n  '+',\n  '.join(part(p)for p in row)+']'

def group(ids,y,origin,t=None):
    rows=[]
    for i in ids:
        r=symbolic_row(i,y,origin,t)
        if rows:
            assert high(rows[-1])==low(r),(i,high(rows[-1]),low(r))
        rows.append(r)
        y+=1
        origin+=edges[i][2]
    return rows

import csv
from functools import lru_cache
from collections import defaultdict

J=defaultdict(list)
for i,(src,*_) in enumerate(edges):
    J[src].append(i)

@lru_cache(None)
def paths(src,cost):
    if src==-1:return ((),) if cost==0 else ()
    if cost<=0:return ()
    return tuple((i,)+p for i in J[src] for p in paths(edges[i][1],cost-len(edges[i][3])))

with (BASE/'pieces.csv').open() as f:
    selected={(p['type'],int(p['symbolic_source']),int(p['symbolic_target']),int(p['choice'])):
              list(map(int,p['edge_numbers'].split())) for p in csv.DictReader(f)}

def produce():
    text=['''import DScheme
/-!
# Finite certificates for both complete arithmetic progressions

Transparent data from graph.json and pieces.csv. Every path, ordered port
list, shift, colour condition and cost is checked by kernel reduction.
-/
namespace Diagonal
open Dir

set_option maxRecDepth 4096
set_option maxHeartbeats 20000000
''']
    names={}
    def tag(r):
        s=layer(r)
        if s not in names:
            ident=f'row{len(names)}'
            names[s]=ident
            text.append(f'def {ident} : Layer := {s}\n')
        return names[s]
    def layers(seq):
        return '['+', '.join(map(tag,seq))+']'
    ground=tag(group([0],0,0)[0])
    text.append(f'''theorem ground_ok : rowOK 0 {ground} = true := by decide +kernel
theorem ground_port : Frame.ports ⟨0,0,0⟩ (below {ground}) = [(origin,endpoint)] := by decide +kernel
theorem ground_line : Frame.row ⟨0,0,0⟩ (entries {ground}) = [(0,false),(0,false),(1,false)] := by decide +kernel
''')
    for c in (168,216,232,280):
        ids=paths(0,c)[0]
        finite=group(ids,0,0)
        rest=layers(finite[1:])
        text.append(f'''/-- Edge IDs {", ".join(map(str,ids))}. -/
def finite{c} : Single where
  floorRow := {ground}
  rest := {rest}
  floor_ok := ground_ok
  floor_port := ground_port
  floor_line := ground_line
  rest_ok := by decide +kernel

theorem value{c} : finite{c}.period={c} := by decide +kernel
''')
    for p in (0,1):
        length=109+48*p
        x=8+2*p
        for mcost in (40,104):
            c=length+mcost+147
            prefix=group(selected[f'L{length}',0,63,0],0,0)
            outward=group([104,194],0,x,-6)
            middle=group(selected[f'M{mcost}',63,60,0],0,x,-6)
            inward=group([702,703,179,180,155,157],0,x+4,-6)
            cap=group(selected['R',60,-1,0],0,x+1)
            s=low(outward[0]); u=low(middle[0]); assert s==u
            u=translated(high(middle[-1]),-len(middle),0,0)
            assert high(prefix[-1])==translated(s,len(prefix),0,0,True)
            assert high(outward[-1])==translated(s,2,0,3)
            assert low(inward[0])==translated(u,0,0,3)
            assert high(inward[-1])==translated(u,6,0,0)
            assert low(cap[0])==translated(u,0,0,0,True) and high(cap[-1])==[]
            f,a,m,b,z=[layers(q)for q in (prefix[1:],outward,middle,inward,cap)]
            label=f'pump{c}'
            text.append(f'''def {label} : Scheme where
  width := 3
  lateral := 0
  sPort := {ports(s)}
  uPort := {ports(u)}
  floorRow := {ground}
  foundation := {f}
  outward := {a}
  bridge := {m}
  inward := {b}
  cap := {z}
  floor_ok := ground_ok
  floor_port := ground_port
  floor_line := ground_line
  foundation_ok := by decide +kernel
  outward_ok := by decide +kernel
  bridge_ok := by decide +kernel
  inward_ok := by decide +kernel
  cap_ok := by decide +kernel

theorem base{c} : {label}.base={c} := by decide +kernel
theorem gain{c} : {label}.gain=128 := by decide +kernel
''')
    text.append('end Diagonal\n')
    return '\n'.join(text)

if __name__=='__main__':
    import sys
    result=produce()
    dest=BASE/'DCounters.lean'
    if '--check' in sys.argv:
        assert result==dest.read_text()
    else:dest.write_text(result)
