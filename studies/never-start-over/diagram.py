"""Render each prescribed compass move as a quarter-circle from side to side."""
from pathlib import Path
from peak import make,add,square,turnword
C='#075951';D='#a14b1d';K='#183e3b'
dirs="NESW"
delta=[(0,1),(1,0),(0,-1),(-1,0)]
def label(x,y,s,size=16,anchor="start",color=K):
    return f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" text-anchor="{anchor}" font-family="Arial,sans-serif">{s}</text>'
def plot(path,title,w,h):
    return [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" role="img" aria-label="{title}"><rect width="{w}" height="{h}" fill="#f3f7f3" rx="10"/>']
def cell(x,y,r,c):
    return f'<rect x="{x-r}" y="{y-r}" width="{2*r}" height="{2*r}" fill="{c}" stroke="#baccc7"/>'
def arc(x,y,d,g,r,color):
    a,b=delta[d];u,v=delta[g]
    assert (d-g)%2==1
    return f'<path d="M{x-r*a} {y+r*b} A{r} {r} 0 0 {int((g-d)%4==1)} {x+r*u} {y-r*v}" fill="none" stroke="{color}" stroke-width="4" stroke-linecap="round"/>'
def grid(o,X,Y,R,w,h,color):
    for a in range(w):
        for b in range(h):
            o.append(cell(X+2*R*a,Y-2*R*b,R,color(a,b)))
def route(o,X,Y,R,x,y,d,moves,color):
    for j,c in enumerate(moves):
        g=dirs.index(c)
        o.append(arc(X+2*R*x,Y-2*R*y,d,g,R,color(j,x,y)))
        a,b=delta[g];x+=a;y+=b;d=g
    return x,y
def save(z,name):Path(name+'.svg').write_text('\n'.join(z+['</svg>'])+'\n')
o=plot('peak','Two laps add a square and avoid the previous one',760,426)
old=square(0,1);new=square(1,2)
assert add(old,1,2)[0]=={**old,**new}
o+= [label(30,31,'An old square stays locked',18,color=C),label(730,31,'Four new locks at the peak',18,'end',D)]
grid(o,55,325,25,14,6,lambda a,b:'#b7dfd9' if (a,b) in old else ('#ffd6ae' if (a,b) in new else 'white'))
o.append('<path d="M18 350H742" stroke="#55726b" stroke-dasharray="5 5"/>')
a='ENES'*2+'EN'*4+'E';e='S'+'ES'*4
assert tuple(map(turnword,[a+'NESW'+e,a+e]))==make(1,2)
assert route(o,55,325,25,0,0,0,a+'NESW'+e,lambda j,x,y:D if len(a)<=j<=len(a)+4 else C)==(13,-1)
o.append(arc(505,125,1,2,25,C))
o+= ['<path d="M55 368V350M705 350V369" stroke="#075951" stroke-width="4"/><path d="M49 357L55 345L61 357Z M699 363L705 375L711 363Z" fill="#075951"/>',label(55,397,"Home",16,"middle"),label(705,397,"Exit +13",16,"middle"),label(380,379,"Lap one takes the orange detour.",17,"middle",D),label(380,404,"Lap two stays on green.",17,"middle",C)]
save(o,'peak')
