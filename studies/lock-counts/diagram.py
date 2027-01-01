"""Render each prescribed compass move as a quarter-circle from side to side."""
from pathlib import Path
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
o=plot("switch","The gate is read twice on the detour, once on the shortcut. Their difference is a square of four R locks.",760,456)
for i in (0,1):
    y=142+i*222
    X=105;R=34
    grid(o,X,y,R,7,2,lambda x,y:'#ffddbf' if x>=5 else 'white')
    t='ENESENESE'
    seq=t+('NESW' if not i else '')+'S'
    o.append(label(68,y-113,'Take the detour' if not i else 'Take the shortcut',20,'start',K))
    o.append(label(X+10*R-52,y+54,'Gate',16,'end',D))
    o.append(f'<path d="M{X+10*R-47} {y+49}l24 -24" stroke="{D}" stroke-width="2"/>')
    o.append(f'<path d="M40 {y+34}H595" stroke="#687772" stroke-dasharray="5 5"/>')
    o.append(f'<circle cx="{X+10*R-23}" cy="{y+25}" r="3.2" fill="{D}"/>')
    assert route(o,X,y,R,0,0,0,seq,lambda j,x,y:D if j>=len(t) else C)==(5,-1)
    for x,top in [(X,True),(X+10*R,False)]:
        color=C if top else D
        o.append(f'<path d="M{x} {y+34}v17" stroke="{color}" stroke-width="4"/>')
        v=y+(31 if top else 54);b=v+(10 if top else -10)
        o.append(f'<path d="M{x-6} {b} L{x} {v} L{x+6} {b}Z" fill="{color}"/>')
        o.append(label(x+17,y+54,"Home" if top else "Exit",16,"start",color))
    for j,s in enumerate((['Gate reads','L then L','28 moves'] if i==0 else ['Gate reads','R','20 moves'])):
        o.append(label(653,y-62+j*36,s,23 if j==1 else 17,'middle',D if j==1 else K))
save(o,'switch')
