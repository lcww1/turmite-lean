"""Independently check positive matching certificates and Hall lower bounds."""
from collections import Counter,defaultdict
import sys,csv,gzip
from pairs import rows
from leaders import E,owner
if not __debug__:raise RuntimeError('assertions required')
def table(name):
 with (E/name).open() as f:
    next(f);return [tuple(map(int,row)) for row in csv.reader(f)]
def optimum(choices,witness,q):
 load=Counter(choices)
 assert 0 not in load and max(load.values())<=q
 if q>1:
    assert len(witness)>(q-1)*len(set().union(*witness))
def main():
 A=defaultdict(list);last=0
 for l in gzip.open(E/'firstfour.csv.gz','rt'):
    t,x,y,d,c,r,*v=map(int,l.split(','))
    assert last<t and c==len(A[x,y]) and r==len(v) and t<=1500000000000
    A[x,y].append((t,*[(n+1)//2 for n in v]))
    last=t
 V=defaultdict(dict);W=defaultdict(dict)
 for k,x,y,*row in rows(E/'schedule.csv.gz'):
    assert (x,y) not in V[k]
    V[k][x,y]=row
 for k,tr,x,y,*row in rows(E/'leaders.csv.gz'):
    assert (x,y) not in W[k]
    W[k][x,y]=(tr,*row)
 assert set(V)=={k for k,*_ in table('capacities.csv')}=={k for a in A.values() if len(a)>=4 for k in range(1,len(a[0])-1)}
 R=Counter();miss=Counter();D=Counter()
 for k,n,z1,z2,q,h,latest,single,maximum,fail in table('capacities.csv'):
    g=V[k];assert len(g)==n
    expected={z:[v[k] for v in history] for z,history in A.items() if len(history)==4 and k+1<len(history[0])}
    assert expected.keys()==g.keys()
    F=[];G=[];solo=Counter();recent=Counter()
    for z,(one,two,d,p,f,w) in g.items():
        a,b,c,e=expected[z]
        assert a<=two<=e and (not one or a<=one<=e) and d in (a,b,c,e) and p in (c,e)
        if f:F.append({a,b,c,e})
        if w:G.append({c,e})
        if a==e:solo[a]+=1
        recent[e]+=1
    assert [sum(solo.values()),max(solo.values(),default=0),max(recent.values())]==[single,maximum,latest]
    assert z2==0 and max(Counter(row[1] for row in g.values()).values())<=2
    used=Counter(row[0] for row in g.values());assert z1==used.pop(0,0)<=2 and max(used.values())<=1
    # Disjoint obstructions. The initial 26 trips and any later
    # singleton-trip groups with two or more claims each give a lower bound.
    floor=max(0,sum(a[-1]<=26 for a in expected.values())-26)
    floor+=sum(count-1 for i,count in solo.items() if i>26)
    assert z1==floor
    optimum([row[2] for row in g.values()],F,q);optimum([row[3] for row in g.values()],G,h)
    R[q]+=1;D[h]+=1;miss[z1]+=1
 assert set(W)=={k for k,*_ in table('limits.csv')}=={k for a in A.values() if len(a)>=3 for k in range(1,len(a[0])-1)}
 for k,n,gap,unpaid,debt,q,delay,num,den,lo,hi in table('limits.csv'):
    g=W[k];assert len(g)==n and not unpaid
    first={}
    for z,a in A.items():
        if len(a)>=3 and k<len(a[0])-1:
            f=owner(*z)
            if f not in first or a[2][0]<A[first[f]][2][0]:first[f]=z
    assert set(first.values())==g.keys()
    direct=[];cert=[];strict=set();small=[];subset=0
    for z,(p,x,y,t1,t2,t3,a,b,c,j,f) in g.items():
        assert (x,y)==owner(*z)
        assert [(v[0],v[k]) for v in A[z][:3]]==[(t1,a),(t2,b),(t3,c)]
        assert a<p<c and p not in strict and j in (a,b,c)
        strict.add(p);small.append(c-a);direct.append(j)
        if f:cert.append({a,b,c})
        subset+=lo<a+2 and c<=hi+1
    assert num==subset and den==hi+1-lo and num<=den and min(small)==gap
    optimum(direct,cert,q)
 if '--extended' in sys.argv:
    before={(r[0],r[2],r[3]):r[:12] for r in rows(E.parent/'leaders.csv.gz')}
    after={(r[0],r[2],r[3]):r[:12] for r in rows(E/'leaders.csv.gz')}
    assert before.items()<=after.items()
    assert set(rows(E.parent/'pairs.csv.gz'))<=set(rows(E/'pairs.csv.gz'))
    print('Unchanged earlier face assignments',len(before),'added',len(after)-len(before))
 print('Verified site schedules',sum(map(len,V.values())),'capacity histogram contacts',dict(R),'right turns only',dict(D),'spares',dict(miss))
 print('Verified grouped assignments',sum(map(len,W.values())),'rings',len(W))
if __name__=='__main__':main()
