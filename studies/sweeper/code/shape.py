"""All-cut count and radius proof by finite end bands and repeated middle tiles."""
from envelope import A,tiles,links,target,start,length,top
from profiles import cuts
from join import save
from collections import defaultdict
from itertools import groupby
from pathlib import Path
import gzip,csv

def stages(n):
    q=n%3
    for name,ids in [('start',[0]),('down',range(n)),('bottom',[n]),('up',reversed(range(n))),('finish',[0])]:
        for j in ids:
            for r,(x,z,h,c) in enumerate(tiles[q,name]):
                yield name,j,r,x,2*j+z,h,c

def region(n,j,stage):
    if stage=='bottom' or j>=n-9:return 'B'
    if stage in ('start','finish') or j<9:return 'T'
    return 'M'

def slots(n,proof=False):
    q=n%3
    word=list(stages(n))
    assert len(word)==length(n)
    # Future of an interior departure. In later cycles only columns -2 and -1
    # are read again. The next cycle reads both, at its columns +1 and +2.
    nxt=set();delta=[0]*len(word)
    for i in reversed(range(len(word))):
        stage,j,r,x,z,h,c=word[i]
        if 17<=z<=2*n-17:
            assert -2<=x<=2
            future=(x,z) in nxt or x<0
            delta[i]=int(c!=5 and future)-int(c!=0)
            nxt.add((x,z))
    # Interior rows have precisely the minimum departure counts.
    assert len(nxt)==5*(2*n-33)
    assert 2*n-17-17+1==2*n-33
    # Use cap links directly, including those whose writers precede the cycle.
    add=defaultdict(list);drop=defaultdict(list)
    for key,l,r,g,c in links(q):
        add[max(l.at(n),0)].append(key)
        drop[r.at(n)].append(key)
    active=set()
    live=2*(2*n-33)
    middle={}
    for i,(stage,j,r,x,z,h,c) in enumerate(word):
        for key in drop[i]:active.remove(key)
        for key in add[i]:
            assert key not in active
            active.add(key)
        band=region(n,j,stage)
        if band=='M':
            assert 17<=z<=2*n-17 and not add[i] and not drop[i]
        # Supports for both vertical signs, relative to the two ends.
        # Check domination of interior and opposite end with slopes fixed.
        if i==0 or drop[i] or add[i]:
            support=[]
            for sign in [-1,1]:
                upper=max(sign*X-Z for cap,X,Z in active if cap=='T')
                lower=max(sign*X+Z for cap,X,Z in active if cap=='B')
                assert upper>=2-17 and lower>=2-17
                assert all(upper>=sign*X-Z-2*n if cap=='B' else lower>=sign*X+Z-2*n for cap,X,Z in active)
                support.append((sign,upper,lower))
        upper=max(u-s*x for s,u,b in support)
        lower=max(b-s*x for s,u,b in support)
        R=max(upper+z,lower+2*n-z)
        j0=0 if band=='T' else n if band=='B' else j
        key=stage,j-j0,r
        L=live+len(active)
        a,b=upper+z-2*j0,lower-z+2*j0
        info=(L-4*n-4*j0,a,b,x,z-2*j0,c,delta[i],h)
        if band=='T':assert b+2*n>=a
        if band=='B':assert a+2*n>=b
        if band=='M':
            assert 4*9<=2*n+b-a<=4*(n-10)
            assert middle.setdefault(key,info)==info
        yield (band,*key),info,(L,R,x,z)
        live+=delta[i]
    assert live==2*(2*n-33)
    # The complete middle is the same tile at each j.
    for st,amt in [('down',4),('up',-4)]:
        assert sum(value[6] for k,value in middle.items() if k[0]==st)==amt

def cert(n):
    table={}
    for key,info,v in slots(n):
        assert table.setdefault(key,info)==info
    return table

def check(through=150):
    output=[];ext=[];ref={}
    for q in range(3):
        n=60+q
        table=cert(n)
        assert table==cert(n+3)
        ref[q]=table
        bounds=defaultdict(list)
        for k,(ell,a,b,x,z,c,delta,h) in table.items():
            band,st,j,r=k
            output.append(dict(q=q,band=band,stage=st,tile=j,offset=r,L0=ell,A=a,B=b,x=x,z0=z,c=c,h=h,interior_delta=delta))
            lo,hi={'T':(0,0),'B':(n,n),'M':(9,n-10)}[band]
            # L-4n and 8n-L cannot decrease at their relevant endpoints.
            bounds['Lmin'].append(4*lo+ell)
            bounds['Lmax'].append(4*hi+ell-4*n)
            bounds['Lres'].append(ell-4-2*z)
            bounds['Rmax'].append(max(2*hi+a,2*n-2*lo+b)-2*n)
            for parity in [0,1]:
                N=n+3*parity
                if band=='M':
                    k0=(2*N+b-a)//4
                    rmin=min(max(2*j+a,2*N-2*j+b) for j in (k0,k0+1))
                else:rmin=2*N+(b if band=='T' else a)
                bounds['Rmin'+str(parity)].append(rmin-N)
        # Every minimum/maximum is attained on a line of the claimed slope.
        assert min(bounds['Lmin'])==min(v[0] for k,v in table.items() if k[0]=='T')
        assert max(bounds['Lmax'])==max(v[0] for k,v in table.items() if k[0]=='B')
        assert max(bounds['Rmax'])==max(v[2] if k[0]=='T' else v[1] for k,v in table.items() if k[0]!='M')
        M=min(bounds['Rmin0'])
        assert M==min(bounds['Rmin1'])
        assert all(min(t for k,t in zip(table,bounds['Rmin'+str(p)]) if k[0]=='M')==M for p in (0,1))
        ext.append(dict(q=q,Lmin_4n=min(bounds['Lmin']),Lmax_8n=max(bounds['Lmax']),Rmin_n=M,Rmax_2n=max(bounds['Rmax']),minLres=min(bounds['Lres']),maxLres=max(bounds['Lres'])))
    print(ext)
    save('constants.csv',ext)
    save('slots.csv',output)
    count=0
    for n,group in groupby(cuts(through),lambda v:v['n']):
        if n<60:continue
        q=n%3
        for w,v in zip(stages(n),group,strict=True):
            st,j,r,x,z,h,c=w
            band=region(n,j,st)
            j0={'T':0,'B':n,'M':j}[band]
            ell,a,b,X,Z,C,delta,H=ref[q][band,st,j-j0,r]
            assert (x,z,h,c)==(X,Z+2*j0,H,C)
            assert (v['x'],v['z'],v['stage'])==(x,z,st)
            assert v['L']==4*n+4*j0+ell
            assert v['R']==max(2*j0+a,2*n-2*j0+b)
            assert v['G']==next(g.at(n) for l,u,g in target(q) if l.at(n)<=v['offset']<u.at(n))
            count+=1
    print('Literal prepared cuts verified',count,'in cycles 60 through',through)
if __name__=='__main__':check()
