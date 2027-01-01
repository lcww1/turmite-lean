"""Discrete upper strands inside the pocket. No graphics libraries needed."""
from pathlib import Path
from collections import Counter
from itertools import product
from hashlib import sha256
from examples import D

def arch(r):
    return [(x,r-abs(x)) for x in range(-r,r+1)]

def field(a,b):
    fixed = {}
    for r in (a,b):
        for u,v in zip(arch(r),arch(r)[1:]):
            tile = tuple(map(min,u,v))
            assert tile not in fixed
            fixed[tile] = 1 if r%2==0 else -1
    return fixed

def traces(a,b,draw):
    ports = list(range(-b,-a)) + list(range(a,b))
    used, paths = Counter(), {}
    for start in ports:
        if start%2: continue
        x,y,h = start,0,0
        path = [(x+.5,0)]
        while y >= 0:
            assert a <= abs(x+.5)+y+.5 <= b
            used[x,y] += 1
            assert used[x,y] <= 2
            assert (x+y+h)%2 == 0
            t = draw(x,y)
            h = (h+t)%4
            dx,dy = D[h]
            path.append((x+.5+dx/2,y+.5+dy/2))
            assert abs(path[-1][0])+path[-1][1] in [a+.5+i for i in range(b-a)]
            x,y = x+dx,y+dy
        paths[start] = path
    assert sorted(int(p[-1][0]-.5) for p in paths.values()) == [i for i in ports if i%2]
    assert any(s*p[-1][0]<0 for s,p in paths.items())
    return paths

def sample(a,b,key):
    fixed = field(a,b)
    def draw(x,y):
        sign = sha256(f'{key},{x},{y}'.encode()).digest()[0]%2
        return fixed.get((x,y),1 if sign else -1)
    return traces(a,b,draw)

def exhaust(a,b):
    fixed = field(a,b)
    cells = [(x,y) for x in range(-b,b) for y in range(b) if a < abs(x+.5)+y+.5 < b]
    counts = Counter()
    for tape in product([1,-1], repeat=len(cells)):
        f = {**fixed, **dict(zip(cells,tape))}
        paths = traces(a,b,lambda x,y:f[x,y])
        counts[sum(s*p[-1][0]<0 for s,p in paths.items())] += 1
    print('Radii',a,b,'free tiles',len(cells),'through paths',sorted(counts.items()))

def picture():
    paths = sample(5,10,3)
    assert len(paths[-8]) == 83 and paths[-8][-1] == (7.5,0)
    print('Displayed arches',[(s,int(p[-1][0]-.5),len(p)-1) for s,p in paths.items()])
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 810 495" role="img">',
           '<title>Five entries and five exits between two arches</title>',
           '<desc>The central path travels from port minus eight to port seven in 82 upper moves.</desc>',
           '<rect width="810" height="495" fill="#fcfaf4" rx="16"/>']
    def point(x,y): return f'{405+36*x:g},{394-36*y:g}'
    def line(p,colour,w):
        out.append('<polyline points="'+' '.join(point(*a) for a in p)+f'" fill="none" stroke="{colour}" stroke-width="{w}" stroke-linecap="round" stroke-linejoin="round"/>')
    def dot(x,y,r,colour,fill):
        X,Y = point(x,y).split(',')
        out.append(f'<circle cx="{X}" cy="{Y}" r="{r}" stroke="{colour}" stroke-width="2.4" fill="{fill}"/>')
    def label(x,y,text,c='#183a4d',fs=18):
        out.append(f'<text x="{x}" y="{y}" text-anchor="middle" font-family="Helvetica,Arial,sans-serif" font-size="{fs}" fill="{c}">{text}</text>')
    band = arch(10)+arch(5)[::-1]
    out.append('<defs><clipPath id="pocket"><polygon points="'+' '.join(point(*a) for a in band)+'"/></clipPath></defs>')
    out.append('<g clip-path="url(#pocket)">')
    for i in range(-10,11):
        line([(i,0),(i,10)],'#d7e0dc',1)
    for j in range(11):line([(-10,j),(10,j)],'#d7e0dc',1)
    out.append('</g>')
    line([(-10.6,0),(10.6,0)],'#506471',2)
    for r,c in [(10,'#006d70'),(5,'#96522f')]:
        line(arch(r),c,4)
        for x,y in arch(r):dot(x,y,3,c,c)
    for s,p in paths.items():
        c = '#af2454' if s==-8 else '#526a78'
        line(p,c,4.4 if s==-8 else 3)
        for (x,y),fill in [(p[0],c),(p[-1],'white')]:
            dot(x,y,5,c,fill)
            label(405+36*x,425,str(int(x-.5)).replace('-','−'),c,17)
    label(170,118,'R arch','#006d70',21)
    line([(-6.4,7.3),(-4.55,5.45)],'#006d70',1.6)
    label(405,322,'L arch','#96522f',21)
    label(405,383,'mirror','#526a78',18)
    label(405,470,'Solid dots mark entries. Open dots mark exits.','#183a4d',21)
    out.append('</svg>')
    Path('pocket.svg').write_text('\n'.join(out)+'\n')

if __name__ == '__main__':
    exhaust(1,4)
    exhaust(2,5)
    picture()
