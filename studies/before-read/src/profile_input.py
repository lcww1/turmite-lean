"""Rebuild peak input for the extension from the published 12T profile.
For each trip only the first date of its highest recorded peak is needed
by heights.save. The same trip may appear on both sides of the boundary.
The max operation retains earlier dates on ties. Trailing columns are
padding ignored by this reduction, not literal site information."""
import gzip,sys
from pathlib import Path
if not __debug__:raise RuntimeError("enable assertions")
with gzip.open(Path('original/study/evidence/twelve/heights.csv.gz'),'rt') as f:
    assert next(f).strip()=='deltaMove,deltaHome,height'
    t=h=0
    for row in f:
        dt,dh,r=map(int,row.split(','))
        t+=dt; h+=dh
        assert dt>0 and dh>0 and r>0 and t<=12000000000000
        print(t,h,r,0,0,0,0,2,sep=',')
