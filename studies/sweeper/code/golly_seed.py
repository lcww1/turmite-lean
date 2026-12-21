from pathlib import Path
import sys, json,hashlib
def board():
    lines=Path("sweeper/inputs/q2-n107.txt").read_text().splitlines()
    assert lines[0].split()==['0','20','3','290']
    return {(1873-i,1077-j):int(c) for j,row in enumerate(lines[1:]) for i,c in enumerate(row) if c!='0'}
def state(t=0):
    a=board();x,y,h=1870,1057,1
    assert len(a)==11667
    for j in range(t):
        c=a.get((x,y),0)
        h=(h+(-1 if c in (0,2) else 1))%4
        a[x,y]=(c+1)%6
        x+=(0,1,0,-1)[h];y+=(1,0,-1,0)[h]
    return dict(format='turmite-golly-state-v1',rule='LRLRRR',step=t,head=[x,y,h,1],cells=sorted([[a,b,c] for (a,b),c in a.items() if c],key=lambda p:(p[1],p[0])))
def digest(s):
    return hashlib.sha256((json.dumps(s,sort_keys=True,separators=(',',':'))+'\n').encode()).hexdigest()
if __name__=='__main__':
    if not sys.argv[1:]: print(json.dumps(state()))
    for filename in sys.argv[1:]:
        q=json.loads(Path(filename).read_text()); u=state(q['step'])
        assert q==u
        print(u['step'],*u['head'],len(u['cells']),digest(u))
