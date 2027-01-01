"""Check the old-ink union at the first periodic phase zero of each start."""
from plans import alignment, plus, run, samples, shift

def standard(z,dy):
    return z if dy==2 else (-z[1],z[0])

def union():
    compact={(1,-1),(2,1),(2,3),(3,2)}
    _,pose,facing=run(compact,(0,0),0,183)
    assert (pose,facing)==((6,1),1)
    K=shift(compact,pose,-1)
    ink=set()
    for i,t,dy,seed in samples():
        k=alignment(t,dy,seed.copy())
        _,p,h=run(seed,(0,0),0,t+(-k)%104)
        assert (h-int(dy<0))%4==1
        board={standard(plus(z,p,-1),dy) for z in seed}
        ink |= board ^ K
    b=K.copy()
    _,p,h=run(b,(0,0),1,104)
    lap=K ^ shift(b,p,-1)
    print('parents, compact difference, combined',len(ink),len(lap),len(ink|lap))
    ink |= lap
    bounds=(max(x for x,y in ink),max(y for x,y in ink),min(x-y for x,y in ink))
    print('max x, max y, min x-y',bounds)
    assert len(ink)==530 and len(lap)==32 and bounds==(5,13,-27)
if __name__=='__main__':
    union()
