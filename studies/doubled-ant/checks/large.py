"""The doubled walk as an independent finite certificate of coverage."""
from check import walk,decode,expand
from coverage import cat
import json

def trial(w,t):
    end,H,base=walk(w,1,t,0)
    T,_,double=walk(w,2,2*t,0)
    assert (end,T)==(t,2*t)
    recovered=decode(w,double,False)
    assert H==recovered==decode(w,double,True)
    assert H.keys()==cat(w).keys()
    assert expand(w,recovered,2)==double and expand(w,recovered,1)==base
    def info(k):
        hh=expand(w,recovered,k)
        return [sum(r[0]==d for r in hh) for d in 'NESW']
    return dict(base=w,T=t,laps=sum(H.values()),catalogue=len(cat(w)),recovered=len(recovered),
                double=len(double),by_heading={k:info(k) for k in [1,2,3,5,6,13,17]})

if __name__=='__main__':
    if not __debug__: raise ValueError('Assertions are required')
    cases=[('RRLL',14512),('RRRRLL',14840),('RRLLLL',2692196),
        ('RRRRLLLLLL',1909260),('RRLLRRLLLL',2930896)]
    print(json.dumps([trial(*c) for c in cases],indent=1))
