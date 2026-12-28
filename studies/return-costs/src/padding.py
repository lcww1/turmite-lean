"""The extra silent starts can be iterated without changing a single exterior move."""
from lift import cases,walk
from accounts import charge
from collections import Counter
from contextlib import redirect_stdout
import io
if not __debug__:raise RuntimeError('Assertions required')
s=cases()[0]
def counts(trace):
 return Counter((x,y) for _,_,x,y,_,_ in trace)
for n in list(range(33))+[100,500]:
 rows=s[:-1]+[16+2*j for j in range(n) for _ in range(4)]+s[-1:]
 with redirect_stdout(io.StringIO()):z=walk(rows)
 g=counts(z)
 assert len(z)==554+8*n and len(rows)==198+4*n
 if not n:
    prefix=[a for a in z if a[0]<198];final=[a[2:] for a in z if a[0]==198]
    outer=[a[2:] for a in z if a[2]>=0]
    assert max(a[3] for a in prefix)==15 and counts(prefix)[-1,15]%5==2
    assert max(a[1] for a in final)<15
 assert [a[2:] for a in z if a[2]>=0]==outer
 assert g[-1,15+2*n]%5==2 and all(g[-1,y]%5==4 for y in range(15,15+2*n))
 assert sum(charge[a%5] for a in g.values())==4*n-3
 assert sum(max(0,-charge[a%5]) for (x,y),a in g.items() if x==-1)==39
print('Silent padding through 32 groups, also 100 and 500. Fixed 108 outer reads, net 4n-3, gross credit 39.')
