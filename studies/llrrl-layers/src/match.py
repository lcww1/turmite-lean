"""Can one assignment pay every LLRRL cut simultaneously?
Exact bipartite matching of replicated unit slots, Hall witnesses on failure.
"""
import csv,sys
from pathlib import Path
from collections import deque,defaultdict
from functools import lru_cache
sys.setrecursionlimit(30000)
def rad(a):
    x,y=a
    return max(abs(x),abs(y),abs(x+1),abs(y+1))
@lru_cache(None)
def neighbours(a):
    x,y=a
    # In reflected axes, a site touches two even face labels.
    labels=[(x+i,y+j) for i in [0,1] for j in [0,1] if not (x+y+i+j)%2]
    assert len(labels)==2
    return frozenset((u-i,v-j) for u,v in labels for i in [0,1] for j in [0,1])-{a}
@lru_cache(None)
def ball(x,h):
    if h==0:return frozenset([x])
    old=ball(x,h-1)
    return old.union(*(neighbours(u) for u in old))
def solve(board,h,mode,R):
    cap=[0,2,4,1,0]
    wants=[x for x in board if board[x]==4]
    adj={}
    for x in wants:
        q=[]
        for y in sorted(ball(x,h)):
            if mode=='cut' and rad(y)<min(rad(x),(R+1)//2):continue
            if mode=='out' and rad(y)<rad(x):continue
            if mode=='same' and rad(y)!=rad(x):continue
            for j in range(cap[board.get(y,0)]):q.append((y,j))
        adj[x]=q
    used={}
    def extend(i,s):
        for u in adj[i[0]]:
            if u in s:continue
            s.add(u)
            if u not in used or extend(used[u],s):
                used[u]=i
                return True
        return False
    for x in wants:
        for j in range(2):extend((x,j),set())
    missing=2*len(wants)-len(used)
    # Alternating reachability gives a cut with deficiency equal to the missing slots.
    matched=set(used.values())
    bad={x for x in wants if any((x,k) not in matched for k in range(2))}
    q=deque(bad); seen=set()
    while q:
        for u in adj[q.popleft()]:
            seen.add(u)
            v=used[u][0]
            if v not in bad:bad.add(v);q.append(v)
    assert 2*len(bad)-len(seen)==missing
    return missing,bad,used
def analyse(boards,out):
    by=defaultdict(dict)
    for a in csv.DictReader(boards.open()):
        R=int(a['R'])
        for x,k in enumerate(a['colours'],-R):
            if k!='0': by[R][(x,int(a['y']))]=int(k)
    out.mkdir(exist_ok=True)
    with (out/'matching.csv').open('w') as f,(out/'payments.csv').open('w') as g,(out/'hall.csv').open('w') as j:
        w=csv.writer(f,lineterminator='\n');u=csv.writer(g,lineterminator='\n');v=csv.writer(j,lineterminator='\n')
        w.writerow(['R','mode','hops','demand','unpaid','witnessSites'])
        u.writerow(['R','hops','x','y','unit','sourceX','sourceY','slot'])
        v.writerow(['R','mode','hops','x','y'])
        for R,b in by.items():
            for mode in ['free','out','cut','same']:
                for h in range(1,7 if mode in ['out','cut'] else 3):
                    miss,X,used=solve(b,h,mode,R)
                    w.writerow([R,mode,h,len(used)+miss,miss,len(X)])
                    for x,y in sorted(X):v.writerow([R,mode,h,x,y])
                    if not miss:
                        if mode=='cut':
                            for (y,m),(x,k) in sorted(used.items()):u.writerow([R,h,*x,k,*y,m])
                        break
    a=list(csv.DictReader((out/'matching.csv').open()))
    for mode in ['free','out','cut','same']:
        for h in sorted({r['hops'] for r in a if r['mode']==mode}):
            bad=[int(r['R']) for r in a if r['mode']==mode and r['hops']==h and int(r['unpaid'])]
            print(mode,h,len(bad),'failures',bad[:10])
if __name__=='__main__':analyse(Path(sys.argv[1]),Path(sys.argv[2]))
