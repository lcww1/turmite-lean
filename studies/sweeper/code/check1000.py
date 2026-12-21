"""Distant test. No tile code or ideal walk is used in the measurement.
Compute five range maxima in a segment tree, then compare the sealed file.
"""
from pathlib import Path
from hashlib import sha256
import sys,csv
start,finish=12689211937,12689237019
N=finish-start
S=1<<N.bit_length()
lowermost=-10**15
size=2*S
trees=[[lowermost]*size for _ in range(5)]
delta=[0]*(N+1)
heads=[]
def store(j,values):
    for tr,value in zip(trees,values):
        if value>tr[j]:tr[j]=value
def update(l,r,values):
    l+=S;r+=S
    while l<r:
        if l&1:store(l,values);l+=1
        if r&1:r-=1;store(r,values)
        l//=2;r//=2
src=Path(sys.argv[1])
print('Physical event digest',sha256(src.read_bytes()).hexdigest())
with src.open() as f:
    next(f)
    for expected,line in enumerate(f,12688815433):
        t,x,y,c,a=map(int,line.split(','))
        assert t==expected and a<t and 0<=c<6
        if start<=t<finish:heads.append((x+y,x-y,-x+y,-x-y,0))
        if c==0 or t<start or a>=finish-1:continue
        assert a>=12688815433
        l=max(start,a+1)-start;r=min(finish,t+1)-start
        delta[l]+=1;delta[r]-=1
        update(l,r,(x+y,x-y,-x+y,-x-y,t-a))
    assert expected+1==12689640015 and len(heads)==N
for tr in trees:
    for j in range(2,size):tr[j]=max(tr[j],tr[j//2])
obs=[]
L=0
for i,head in enumerate(heads):
    L+=delta[i]
    stats=[tr[S+i]-q for tr,q in zip(trees,head)]
    obs.append((i,L,max(stats[:4]),stats[4]))
folder=Path('sweeper/data')
src=folder/'prediction-1000.csv'
assert sha256(src.read_bytes()).hexdigest()==(folder/'forecast-1000.txt').read_text().splitlines()[-1].split()[0]
with src.open() as f:
    next(f)
    for data,line in zip(obs,f,strict=True):
        expect=tuple(map(int,line.split(',')))
        assert expect==data,(expect,data)
for name,col in zip(['L','R','G'],list(zip(*obs))[1:]):
    print(name,'range',min(col),max(col),'first offsets',col.index(min(col)),col.index(max(col)))
print('PASS',len(obs),'physical cuts,',3*len(obs),'values')
