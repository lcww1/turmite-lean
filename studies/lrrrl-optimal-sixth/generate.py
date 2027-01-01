from collections import deque
from pathlib import Path
import json
CAP=((0,1,6,1),(3,4,1,4),(0,5,6,5))
LIMIT=((3,4,5,2),(3,6,5,4),(5,6,7,4))
def moves(role,s):
    f=1 if role>=3 else role
    for start in range(4):
        t,u,d=map(list,s)
        b=0
        for r in range(5):
            i=(start+r)%4
            v=t[i];L=v%5 in (0,4)
            focus=(f==0 and i==2) or (f==1 and i==0)
            if not r and not L:u[i]+=1
            if not r and (focus or (f and i%2)) and v in (5,10):b+=2 if i==0 and (role==3 or (role==4 and v==5)) else 1
            if r and focus and v in (1,2,3):b+=2 if i==0 and (role==3 or (role==4 and v==5)) else 1
            t[i]=v+1 if v<15 else 11
            if L==bool(r):
                if r:
                    for h in range(r,4):d[(start+h)%4]+=1
                break
        else:raise ValueError('long excursion')
        if all(u[j]<=CAP[f][j] and d[j]<=LIMIT[f][j] for j in range(4)):
            yield start,(tuple(t),tuple(u),tuple(d)),b
def closure(f):
    root=((0,)*4,)*3
    ids={root:0};states=[root];edges=[]
    for s in states:
        row=[]
        for j,v,c in moves(f,s):
            if v not in ids:ids[v]=len(states);states.append(v)
            row.append((j,ids[v],c))
        edges.append(row)
    N=len(states)
    score=[-1]*N;score[0]=0
    Q=deque([0]);prev={}
    while Q:
        i=Q.popleft()
        for j,k,c in edges[i]:
            if score[i]+c>score[k]:
                score[k]=score[i]+c;prev[k]=i,j;Q.append(k)
    assert N<2**17 and min(score)==0 and max(score)<16
    arr=[];final=[]
    for j,((t,u,d),q,row) in enumerate(zip(states,score,edges)):
        key=sum((t[i]+16*u[i]+256*d[i])<<(12*i) for i in range(4))
        arr.append(key+(q<<48)+sum(k<<(52+17*i) for i,k,c in row))
        if t==(11,)*4:
            final.append((u,d,q))
            assert (q<=6 if f==4 else q<=10 if f==3 else q==0 if f==0 else (q<=5 or (q==6 and u==(1,4,1,2) and d==(3,2,5,4))) if f==1 else q<=3 and (q<3 or d[0]<d[2]+3))
            if q==6 and f==1:
                word=''
                while j:
                    j,i=prev[j];word=str(i)+word
                print('exception',word)
    print('FGHWB'[f],N,len(final),max(q for u,d,q in final))
    return arr
def tree(entries):
    if len(entries)==1:return entries[0][1]
    k=len(entries)//2
    return f"(if u < {entries[k][0]} then {tree(entries[:k])} else {tree(entries[k:])})"
def join(L):
    if len(L)==1:return L[0]
    k=len(L)//2
    return '(combine '+join(L[:k])+' '+join(L[k:])+')'
def emit(name,imports,lines):
    with open(name+'.lean','w') as h:
        for imp in imports:print('import '+imp,file=h)
        print('namespace Nine\nset_option maxRecDepth 12000\nset_option maxHeartbeats 30000000',file=h)
        if name.startswith(('CheckB','CertB')):
            lines=[line.replace("Part Role.B","Extra.Part Role.G").replace(" := part "," := Extra.part ").replace("(combine ","(Extra.combine ") for line in lines]
        print(*lines,sep='\n',file=h)
        print('end Nine',file=h)
def build(f,arr):
    blocks=[(k//32,hex(sum(x<<(120*i) for i,x in enumerate(arr[k:k+32])))) for k in range(0,len(arr),32)]
    pieces=[];defs=[]
    for k in range(0,len(blocks),16):
        tag='slab'+f+str(k)
        pieces.append((k,tag+' u'))
        var='u' if k+1<len(blocks) else '_u'
        defs.append(f'def {tag} ({var} : Nat) : Nat := '+tree(blocks[k:k+16]))
    defs.append(f'def tab{f} (i : Nat) :=\n  let u := i/32\n  let w := {tree(pieces)}\n  (w >>> (120*(i%32))) % 2^120')
    emit("Table"+f,["Extra" if f=="B" else "Core"],defs)
    N=len(arr);imports=[];chunks=[]
    for lo in range(0,N,4000):
        hi=min(lo+4000,N)
        lines=[];proofs=[]
        for a in range(lo,hi,48):
            b=min(hi,a+48)
            proofs.append('ok'+f+str(a))
            lines.append(f'theorem ok{f}{a} : Part Role.{f} tab{f} {N} {a} {b} := part (by decide +kernel)')
        chunks.append(f'chunk{f}{lo}')
        lines.append(f'theorem chunk{f}{lo} : Part Role.{f} tab{f} {N} {lo} {hi} := '+join(proofs))
        imports.append('Check'+f+str(lo))
        emit(imports[-1],['Table'+f],lines)
    emit('Cert'+f,imports,[f'theorem checked{f} : Part Role.{f} tab{f} {N} 0 {N} := '+join(chunks),f'#print axioms checked{f}'])
if __name__=='__main__':
    for i,f in enumerate('FGHWB'):build(f,closure(i))
