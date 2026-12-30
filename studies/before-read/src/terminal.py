"""Decode the 64-bit macOS progress report and check the endpoint."""
from pathlib import Path
import csv,struct,sys
rep,seed,dest=map(Path,sys.argv[1:4])
raw=rep.read_bytes()
T,R,p=struct.unpack_from('<qii',raw)
n=seed.stat().st_size
assert (n,len(raw)) in [(9232,11168),(16400,18976)] and raw[16:16+n]==seed.read_bytes()
rows=[]
for r,(n,f,l,g,h) in enumerate(struct.iter_unpack('<5q',raw[16+n:])):
    assert r<=R+1 or n==0
    if r<=R+1:rows.append([R,T,r,n,39200*p*r+350,h,f,l,g])
assert sum(a[3] for a in rows)==T
with dest.open('w') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow('R T r visits threshold firstHeavy firstVisit lastVisit widestGap'.split())
    w.writerows(rows)
