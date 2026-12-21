"""Commit integer profiles before running the distant physical test."""
from shape import cert,region,stages
from envelope import target,length
from join import d,E,I,save
from hashlib import sha256
n=1000
base=E-I
def at(j):return base+sum(length(k) for k in range(j))
def run():
    profiles=[]
    template=cert(61)
    for i,(st,j,r,*_) in enumerate(stages(n)):
        band=region(n,j,st)
        j0={'T':0,'B':n,'M':j}[band]
        l,a,b=template[band,st,j-j0,r][:3]
        gap=next(g.at(n) for lo,hi,g in target(1) if lo.at(n)<=i<hi.at(n))
        profiles.append(dict(offset=i,L=4*n+4*j0+l,R=max(2*j0+a,2*n-2*j0+b),G=gap))
    save('prediction-1000.csv',profiles)
    print('Trial',n,'clocks',at(n-16),at(n),at(n+1),at(n+17))
    print(len(profiles),[(k,min(v[k] for v in profiles),max(v[k] for v in profiles)) for k in 'LRG'])
    print(sha256((d/'prediction-1000.csv').read_bytes()).hexdigest(),' prediction-1000.csv')
if __name__=='__main__':run()
