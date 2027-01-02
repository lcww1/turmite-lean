"""Reproduce both figures using only Python 3.9+ and the finite turn records."""
from pathlib import Path
from html import escape
import sys
if not __debug__:raise RuntimeError('Keep assertions enabled')
def draw(w,h,desc):
    return [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" role="img" aria-label="{desc}" font-family="Helvetica,Arial,sans-serif" fill="#163f48"><rect width="{w}" height="{h}" fill="#f2f3ec" rx="14"/>']
def label(x,y,s,size=18,color="#163f48",anchor="middle",bold=500):
    return f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" font-weight="{bold}" text-anchor="{anchor}">{escape(str(s))}</text>'
def replay(draws,locked):
    fresh=iter(draws)
    seen=set()
    x,y,u,v=0,0,0,1
    n=0
    while y>=0:
        i=(x,y)
        if i in locked:
            b=locked.pop(i)
        else:
            assert i not in seen
            b=locked[i]=next(fresh)
        seen.add(i)
        u,v=(v,-u) if b=="R" else (-v,u)
        x,y=x+u,y+v
        n+=2
    assert next(fresh,None)==None
    return x,n
def clocks():
    tape=['LL','','RR','','LRLRRLRLRRRLLLRLLRRLLLLLRLRRRLLRRRLLLRLRRRLLRLLLLRLLRLLLLLLLLLLRRLLLLLRRLLRRLLRLRL','RL','LL','']
    locked={}
    rows=[replay(t,locked) for t in tape]
    assert rows==[(-1,4),(-1,4),(1,4),(1,4),(-9,228),(-9,44),(-1,4),(-1,4)]
    print("Exit and physical moves",rows)
    t=[n for _,n in rows]
    assert sum(t)==296
    a=draw(672,303,"Six of eight laps take four moves. Together they occupy 24 of 296 moves.")
    a+= [label(28,36,"Count the laps",23,anchor="start",bold=700),
         label(644,36,"6 of 8",22,"#006660","end",700),
         label(28,168,"Count the moves",23,anchor="start",bold=700),
         label(644,168,"24 of 296",22,"#006660","end",700)]
    for j,n in enumerate(t):
        col="#006d6b" if n==4 else ("#763731" if j==4 else "#975023")
        x=28+78*j
        a.append(f'<rect x="{x}" y="58" width="70" height="52" rx="5" fill="{col}"/>')
        a.append(label(x+35,92,n,23,"white",bold=700))
        a.append(label(x+35,130,j+1,15))
        x=28+sum(t[:j])*616/296
        dx=n*616/296
        a.append(f'<rect x="{x}" y="187" width="{dx}" height="51" fill="{col}" stroke="#f2f3ec" stroke-width="1"/>')
        if n>4:a.append(label(x+dx/2,220,n,22,"white",bold=700))
    for i,(s,c) in enumerate([("Four moves","#006d6b"),("Lap 5","#763731"),("Lap 6","#975023")]):
        x=[28,290,478][i]
        a.append(f'<circle cx="{x+8}" cy="270" r="7" fill="{c}"/>')
        a.append(label(x+25,276,s,18,anchor="start"))
    Path("clocks.svg").write_text("".join(a)+"</svg>\n")
def route(h,odd,b):
    m=-(h%2)
    w={(x,y):("R" if x%2 else "L") for y in range(h) for x in range(-2,2)}
    w[m-1,h]="L"
    if odd:
        w[m,h]="R"
        w[m,h+1]=w[m+1,h+1]="L"
    else:w[m+1,h]="R"
    assert len(w)<=4*h+4
    key=m+odd,h
    assert key not in w
    w[key]=b
    steps=[(0,-1)]
    x,y,u,v=0,0,0,1
    while y>=0:
        steps.append((x,y))
        u,v=(v,-u) if w[x,y]=="R" else (-v,u)
        x,y=x+u,y+v
        assert len(steps)<=4*h+7
    assert x==(-1 if b=="L" else 1)
    assert key in steps
    return w,key,steps+[(x,y)]
def ladder():
    for h in range(257):
        for odd in [0,1]:
            for b in "LR":route(h,odd,b)
    print("Tested 1,028 four-column paths at heights 0 through 256.")
    a=draw(680,488,"At height five only the orange tile changes. The left path exits at minus one and the right path at plus one.")
    for j,b in enumerate("LR"):
        w,key,p=route(5,1,b)
        print("Target",key,b,"physical moves",2*(len(p)-2),"port",p[-1][0])
        a.append(f'<g transform="translate({64+j*340} 55)">')
        a.append(label(104,-18,"Target turns "+("left" if not j else "right"),22,bold=700))
        for (x,y),v in w.items():
            u,t=(x+2)*52,(6-y)*52
            c="#f1b969" if (x,y)==key else "#ffffff"
            a.append(f'<rect x="{u}" y="{t}" width="52" height="52" fill="{c}" stroke="#afc6c3"/>')
            a.append(label(u+26,t+32,v,17,"#203542" if c!="white" else "#60747b",bold=600))
        pts=" ".join(f"{(x+u+5)*26},{(13-y-v)*26}" for (x,y),(u,v) in zip(p,p[1:]))
        a.append(f'<polyline points="{pts}" fill="none" stroke="#037774" stroke-width="5" stroke-linejoin="round"/>')
        a.append('<path d="M-15 364H223" stroke="#a4784a" stroke-width="3"/>')
        for x in [-1,0,1]:
            a.append(label((x+2)*52+26,389,["−1","0","+1"][x+1],18,bold=700 if x==p[-1][0] else 400))
        a.append(label(130,415,"start",16,"#006d6b"))
        a.append(label((p[-1][0]+2)*52+26,415,"exit",16,"#77452a"))
        a.append("</g>")
    Path("ladder.svg").write_text("".join(a)+"</svg>\n")
if __name__=="__main__":
    clocks()
    ladder()

