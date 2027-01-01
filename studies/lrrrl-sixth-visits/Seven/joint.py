from pathlib import Path
from itertools import product
from collections import Counter
from ast import literal_eval
T={f:{} for f in 'BCD'}
for line in Path("budgets.log").read_text().splitlines():
    f=line[0]
    if 'candidate' in line:continue
    e=literal_eval(line[2:line.index(')')+1])
    T[f][e]=int(line.split()[-2])
ans=[]
for f,v in T.items():
    print(f,len(v),Counter(v.values()))
for b,c,d in product(*T.values()):
    if all(a+x==16 for a,x in zip((b[1],b[2],c[0],c[1],c[2],c[3]),(c[3],c[0],d[2],d[3],d[0],d[1]))):
        h=T['B'][b],T['C'][c],T['D'][d]
        ans.append((b,c,d,h,h[0]+h[1]+2*h[2]))
print(len(ans),Counter(t[-1] for t in ans))
for u in ans:print(*u)
assert [len(t) for t in T.values()]==[6,20,96]
assert Counter(t[-1] for t in ans)=={14:2,15:1,17:1}
assert [t[:3] for t in ans if t[-1]>=16]==[((8,7,8,7),(8,9,8,9),(8,7,8,7))]
