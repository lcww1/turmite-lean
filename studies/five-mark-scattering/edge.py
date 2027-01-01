"""Literal counterexample to a uniform lap-20 cutoff, from Bartosz's comment."""
from probe import samples,alignment
from plans import start
from literal import walk

row=next(r for r in samples() if r[3]=={(1,-1),(2,-2),(3,-3),(6,0)})
i,t,h,b=row
j=(2325-t+alignment(t,h,b.copy()))%104
assert j==29
for n,hit,x,y,r,z in [(20,2325,45,-50,13347,-25),(21,2429,47,-52,16591,-97)]:
    u,d,_,m,_=start(row,j,n)
    assert (u,m)==(hit,(x,y))
    assert walk(b,m,r)==(hit,0,z)
    print('lap',n,'phase',j,'mark',m,'first read',hit,'first wall',r,(0,z))
