from collections import deque
def transitions(s):
    m,t,a,b=s
    for i in range(4) if m==4 else [m]:
        active=i in (0,2)
        h=int(active and m!=4 and t[i]==4)
        e=int(active and m==4 and t[i]==0)
        left=t[i] in (0,4,5)
        skip=int(m==4 and not left)
        u=list(t)
        u[i]=(u[i]+1)%5
        y=(4 if (m!=4)==left else (i+1)%4,tuple(u),min(3,a+h),min(3,b+e))
        yield i,y,skip-2*(h+e)
root=(4,(5,)*4,0,0)
Q=deque([root])
dist={root:0}
pending={root}
while Q:
    v=Q.popleft()
    pending.remove(v)
    for i,w,z in transitions(v):
        val=dist[v]+z
        if val<dist.get(w,10**9):
            assert val>=-100
            dist[w]=val
            if w not in pending:
                Q.append(w)
                pending.add(w)
print(len(dist),min(dist.values()),max(dist.values()))
for a in range(4):
    print([dist.get((4,(1,)*4,a,b)) for b in range(4)])

from pathlib import Path
import json
idx={x:i for i,x in enumerate(dist)}
assert len(idx)<65536
def pack(s):
    m,t,a,b=s
    p=dist[s]+1
    assert 0<=p<32
    z=m+sum(l<<(3+3*j) for j,l in enumerate(t))+(a<<15)+(b<<17)+(p<<19)
    return z+sum(idx[y]<<(24+16*i) for i,y,_ in transitions(s))
rows=[pack(s) for s in dist]
def tree(L):
    if len(L)==1:return L[0][1]
    k=len(L)//2
    return f"(if u < {L[k][0]} then {tree(L[:k])} else {tree(L[k:])})"
def emit(name,imports,lines):
    with open(name+'.lean','w') as stream:
        for imp in imports:print("import "+imp,file=stream)
        print("namespace PairLaw\nset_option maxRecDepth 12000\nset_option maxHeartbeats 20000000",file=stream)
        print(*lines,sep="\n",file=stream)
        print("end PairLaw",file=stream)
blocks=[(k//32,hex(sum(x<<(88*i) for i,x in enumerate(rows[k:k+32])))) for k in range(0,len(rows),32)]
pieces=[];defs=[]
for k in range(0,len(blocks),16):
    tag='slab'+str(k)
    pieces.append((k,tag+' u'))
    var='u' if k+1<len(blocks) else '_u'
    defs.append(f'def {tag} ({var} : Nat) : Nat := '+tree(blocks[k:k+16]))
defs.append(f'def tab (i : Nat) :=\n  let u := i/32\n  let w := {tree(pieces)}\n  (w >>> (88*(i%32))) % 2^88')
emit("Table",["Core"],defs)
def joined(parts):
    if len(parts)==1:return parts[0]
    k=len(parts)//2
    return '(combine '+joined(parts[:k])+' '+joined(parts[k:])+')'
N=len(rows)
imports=[];chunks=[]
for lo in range(0,N,6000):
    hi=min(lo+6000,N)
    lines=[];proofs=[]
    for a in range(lo,hi,96):
        b=min(hi,a+96)
        proofs.append('ok'+str(a))
        lines.append(f'theorem ok{a} : Part tab {N} {a} {b} := part (by decide +kernel)')
    chunks.append(f'chunk{lo}')
    lines.append(f'theorem chunk{lo} : Part tab {N} {lo} {hi} := '+joined(proofs))
    imports.append('Check'+str(lo))
    emit(imports[-1],['Table'],lines)
emit('Certificate',imports,[f'theorem checked : Part tab {N} 0 {N} := '+joined(chunks),'#print axioms checked'])
