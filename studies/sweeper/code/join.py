"""Compare the live links actually carried over the two entry clocks."""
from pathlib import Path
import csv
from golly_seed import board
d=Path('sweeper/data')
I=241814
E=12676478447
H=63610
def save(file,rows):
    with (d/file).open('w') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
def init():
    r=Path('sweeper/inputs/q0-n0.txt').read_text().splitlines()
    assert r[0]=='0 20 3 76'
    a={(i-3,j-14):int(c) for j,row in enumerate(r[1:]) for i,c in enumerate(row) if c!='0'}
    return a,(0,6,3)
def step(a,z):
    x,y,h=z;c=a.get((x,y),0)
    h=(h+(1 if c in (0,2) else -1))%4
    a[x,y]=(c+1)%6
    return (x+(0,1,0,-1)[h], y+(-1,0,1,0)[h],h)
def toAtlas(z):
    x,y,h=z;return 1549-x,956-y,(-h)%4
def run():
    a,z=init()
    last={}
    for t in range(I):
        last[z[:2]]=t
        z=step(a,z)
    assert z==(-321,-101,3)
    f=board()
    assert {(1549-x,956-y):c for (x,y),c in a.items() if x<=-274 and c}==f
    with (d/'writers.csv').open() as src:
        previous={(int(r['x']),int(r['y'])):(int(r['last_departure']),int(r['colour'])) for r in csv.DictReader(src)}
    assert {p:c for p,(k,c) in previous.items()}==f
    x,y,h=1870,1057,1
    hits=[]; trace=[];seen=set()
    for t in range(H):
        assert (x,y,h)==toAtlas(z) and x>=1823
        q=x,y;c=f.get(q,0)
        assert c==a.get(z[:2],0)
        if q not in seen and c:
            r=last[z[:2]]
            b=previous[q][0]
            hits.append(dict(offset=t,x=x,y=y,read=c,ideal_write=r,blank_write=b,ideal_gap=I+t-r,blank_gap=E+t-b,equal=int(I-r==E-b)))
        seen.add(q)
        h=(h+(3 if c in (0,2) else 1))%4
        f[q]=(c+1)%6
        x+=(0,1,0,-1)[h];y+=(1,0,-1,0)[h]
        z=step(a,z)
    assert (x,y,h)==toAtlas(z)==(1921,1074,1)
    save('entrance-links.csv',hits)
    wrong=[v for v in hits if not v['equal']]
    assert len(hits)==578 and not wrong and hits[-1]['offset']==10434
    print('entry live',len(hits),'mismatched ages',len(wrong),'last read',hits[-1]['offset'])
    if wrong:print('last wrong',wrong[-1])
    print('largest entry age gap',max(v['ideal_gap'] for v in hits),max(v['blank_gap'] for v in hits))
if __name__=='__main__':run()
