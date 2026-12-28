"""Independent finite check from the compact witness, omitting all histories
after a cut is certified by the support bound. Uses the two faces inferred
directly from the heading. No geometric end lookup, no trace of prior pairs.
"""
from compact import read
from accounts import ev,save
from collections import Counter
import sys,gzip,csv
if not __debug__:raise RuntimeError('Enable assertions')
def test():
 board=Counter();owners=set();flagged=set();retired={}
 Y=[0]*50;V=[0]*50;first=[None]*50
 floor=1;last=0;num=0
 fx,fy,fd=0,0,0
 for t,x,y,d in read(ev/'prefix.xz'):
    assert t>last and -47<x<47 and -47<y<47
    if t<=10000:
        assert t==last+1 and (x,y,d)==(fx,fy,fd)
        fd=(fd+(1 if 'LLRRL'[board[x,y]%5]=='R' else -1))%4
        fx+=[0,1,0,-1][fd];fy+=[1,0,-1,0][fd]
    last=t;num+=1
    near=(x+[0,0,1,1][d],y+[0,1,1,0][d]);far=(2*x+1-near[0],2*y+1-near[1])
    r=max(-x,x+1,-y,y+1)
    if max(map(abs,near))==r:near,far=far,near
    assert max(map(abs,far))==r and max(map(abs,near))==r-1 and r>=floor
    owners.add(far)
    if board[x,y]%5 in (2,3):Y[r]+=1
    board[x,y]+=1
    for h,(a,b) in ((r,far),(r-1,near)):
        if h<=floor or (a,b) not in owners:continue
        z=[board[a,b]%5,board[a-1,b]%5,board[a-1,b-1]%5,board[a,b-1]%5]
        if a==h:l,u=(1,2),(3,0)
        elif a==-h:l,u=(3,0),(1,2)
        elif b==h:l,u=(2,3),(0,1)
        else:
            assert b==-h
            l,u=(0,1),(2,3)
        col=any(z[j]==4 for j in l) and any(z[j] in (0,3,4) for j in u)
        if col!=((a,b) in flagged):
            if col:flagged.add((a,b))
            else:flagged.remove((a,b))
            V[h]+=1 if col else -1
    count=0
    for k in range(37,floor-1,-1):
        assert 17*count<=2*Y[k],(k,t,count,Y[k])
        if count and (not first[k] or first[k][0]*Y[k]<count*first[k][1]):
            first[k]=count,Y[k],t
        count+=V[k]
    while floor<38 and Y[floor]>=20000:
        retired[floor]=t;floor+=1
    if t==324:
        assert first[1]==(6,51,324)
        print('Direct blank replay equality',sorted(flagged))
 final=set();tot=Counter()
 with gzip.open(ev/'sites.csv.gz','rt') as f:
    for row in csv.DictReader(f):
        if int(row['T'])==10**12:
            p,q,n=map(int,(row['x'],row['y'],row['visits']))
            r=max(-p,p+1,-q,q+1);tot[r]+=n
            final.add(next((u,v) for u in (p,p+1) for v in (q,q+1) if (u+v)%2==0 and max(abs(u),abs(v))==r))
            if r>=floor:assert board[p,q]==n
 assert owners<=final and len(final)*17<40000 and len(final)==2203
 assert sum(tot.values())==10**12 and max(tot)<=37
 assert sum(n for (p,q),n in board.items() if max(-p,p+1,-q,q+1)>=floor)==sum(n for r,n in tot.items() if r>=floor)
 rows=[['d','retired','peakV','Y','firstPeakTime']]
 for k in range(1,38):rows.append([k-1,retired.get(k,0),*(first[k] or (0,0,0))])
 save(ev/'finite.csv',rows)
 for a,b in zip(list(csv.DictReader((ev/'chronology.csv').open())),rows[1:]):
    assert tuple(map(int,[a['visibleAtPeakRatio'],a['atY'],a['time']]))==tuple(b[2:])
 print(num,'relevant moves,',len(retired),'retired cuts, endpoint support',len(final))
 print('17V <= 2Y through one trillion. All 37 per-cut maxima match.')
if __name__=='__main__':test()
