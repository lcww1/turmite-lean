"""Rebuild the independent choice tables from the two public finite inputs."""
from generate import group,paths,selected,layer,ports,low,high,translated,BASE
import sys

S=(57,63)
U=(60,76)
def generate():
    tables=['''import DCounters
import DSigns
/-!
# Transparent row choices

A zero-based option designates a target interface by its low bit. The
other bits select the internal route between the two interfaces. We use
the two or eight choices with unit horizontal origin shift per target.
-/
namespace Diagonal.Choice
open Dir
def bit {n : Nat} (i : Fin n) : Fin 2 := ⟨i.val%2,by omega⟩
def offset (p : Bool) : Nat := if p then 48 else 0
def prefixDepth (p : Bool) : Nat := if p then 12 else 8
def prefixX (p : Bool) : Int := if p then 10 else 8
def prefixCost (p : Bool) : Nat := 106+offset p
def shortDepth (p : Bool) : Nat := if p then 18 else 14
def nextDepth (p : Bool) : Nat := if p then 22 else 18
''']
    names={}
    def tag(r):
        t=layer(r)
        if t not in names:
            n=f'piece{len(names)}'
            names[t]=n
            tables.append(f'def {n} : Layer := {t}\n')
        return names[t]
    def encoded(block):
        return '['+', '.join(tag(r) for r in block)+']'
    def start(x):return 'true' if x else 'false'
    def put(name,args,terms):
        pairs=[(k,encoded(block))for k,block in terms.items()]
        tables.append(f'def {name} : {args} → List Layer\n'+'\n'.join(
            '| '+', '.join(start(k) if type(k)==bool else ('_' if k==15 else str(k)) for k in idx)+' => '+v for idx,v in pairs)+'\n')
    P={}
    Up={}
    Down={}
    R={}
    Small={}
    Next={}
    M={40:{},104:{}}
    for a in [0,1]:
        for b in [0,1]:
            Up[a,b]=group(selected['A',S[a],S[b],0],0,0,-6)
            Down[a,b]=group(selected['B',U[a],U[b],0],0,1,-6)
        R[a,]=group(selected['R',U[a],-1,0],0,0)
        for cost,count in ((40,4),(104,16)):
            for j in range(count):
                M[cost][a,j]=group(selected[f'M{cost}',S[a],U[j%2],j//2+(2 if cost==104 and a==0 else 0)],0,0,-6)
    for p in (False,True):
        Small[p,]=group(paths(0,168+48*p)[0],0,0)[1:]
        for j in range(4):
            P[p,j]=group(selected[f'L{109+48*p}',0,S[j%2],j//2],0,0)[1:]
            Next[p,j]=group(paths(0,232+48*p)[j],0,0)[1:]
    startSet=[low(Up[i,0][0])for i in [0,1]]
    finishSet=[high(Down[0,i][-1])for i in [0,1]]
    finishSet=[translated(x,-2,0,0)for x in finishSet]
    def port(n,x):
        tables.append(f'def {n} : Fin 2 → List Request\n| 0 => {ports(x[0])}\n| 1 => {ports(x[1])}\n')
    port('entrance',startSet)
    port('exitPort',finishSet)
    for (p,j),r in P.items():
        x=8+2*p
        assert high(r[-1])==translated(startSet[j%2],8+4*p,x,x,True)
    for (i,j),r in Up.items():
        assert low(r[0])==startSet[i]
        assert high(r[-1])==translated(startSet[j],2,0,3)
    for (i,j),r in Down.items():
        assert low(r[0])==translated(finishSet[i],0,0,1)
        assert high(r[-1])==translated(finishSet[j],2,0,0)
    for (i,),r in R.items():
        assert low(r[0])==translated(finishSet[i],0,0,0,True)
    for blocks in M.values():
        for (i,j),r in blocks.items():
            assert low(r[0])==startSet[i]
            assert high(r[-1])==translated(finishSet[j%2],len(r),1,1)
    put('short','Bool',Small)
    put('next','Bool → Fin 4',Next)
    put('first','Bool → Fin 4',P)
    put('outward','Fin 2 → Fin 2',Up)
    put('middle40','Fin 2 → Fin 4',M[40])
    put('middle104','Fin 2 → Fin 16',M[104])
    put('inward','Fin 2 → Fin 2',Down)
    put('top','Fin 2',R)
    tables.append('end Diagonal.Choice\n')
    print('Unique finite row templates',len(names))
    return '\n'.join(tables)

if __name__=='__main__':
    result=generate()
    target=BASE/'DChoiceData.lean'
    if '--check'in sys.argv:assert result==target.read_text()
    else:target.write_text(result)
