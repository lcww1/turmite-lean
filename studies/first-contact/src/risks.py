"""One row per home trip attaining at least 23. Test a first rise from k
to k+1 once per trip, with the whole of that trip excluded. At these
cutoffs the sparse recording gate never censors a visit. The date in
the height file is the first attainment of the final peak and need
not be the date of an earlier rise. Do not use it as the time of a rise.
"""
import gzip,sys,csv
from collections import Counter
from pathlib import Path
if not __debug__:raise RuntimeError("assertions required")
D=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(exist_ok=True)
N=Counter();vis=Counter();worst={};seed={};bad=[];j=t=0
with gzip.open(D/'heights.csv.gz','rt') as f:
 assert next(f).strip()=='deltaMove,deltaHome,height'
 for line in f:
    a,b,r=map(int,line.split(','));t+=a;j+=b
    assert min(a,b,r)>0
    if r<23:continue
    for k in range(23,r):
        v,w=N[k],N[k+1]
        slack=2*(v+1)-3*(w+1)
        if k not in seed:seed[k]=(j,v,w)
        if k not in worst or slack<worst[k][0]:worst[k]=(slack,j,v,w)
        if v==0 or slack==0:bad.append((j,k,v,w))
        vis[k]+=1
    for k in range(23,r+1):N[k]+=1
with (out/'rises.csv').open('w') as f:
 w=csv.writer(f,lineterminator='\n')
 w.writerow('k checks firstTrip initialNear initialFar minSlack worstTrip near far'.split())
 for k in sorted(vis):w.writerow([k,vis[k],*seed[k],*worst[k]])
with (out/'exceptions.csv').open('w') as f:
 w=csv.writer(f,lineterminator='\n');w.writerow('trip k near far'.split());w.writerows(bad)
print('eligible trip / cutoff pairs',sum(vis.values()),'trips reaching 24+',N[24])
print('range',min(vis),max(vis),'min',min((*v,k) for k,v in worst.items()),'flags',len(bad),bad[:8])
print('first shortfall among initial supplies',min((v[1],k) for k,v in seed.items()))
