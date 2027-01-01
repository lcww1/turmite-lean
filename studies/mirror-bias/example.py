"""Check and draw one finite configuration from the argument in BlockMerge."""
from pathlib import Path
from itertools import product

def square(n):
    return set(product(range(-n,n+1),repeat=2))
def tiles(n):
    return set(product(range(-n,n),repeat=2))
def ends(c,primary):
    x,y=c
    return ((x,y),(x+1,y+1)) if ((x+y)%2==0)==primary else ((x,y+1),(x+1,y))
def tile(a,b):
    return tuple(map(min,a,b))

m,n=4,8
E,T=tiles(n+1),tiles(m)
rim=square(n+1)-square(n)
paths=[[(s*(m+j),j%2) for j in range(6)] for s in [-1,1]]
dual=[[(1-j%2,s*(m+j)) for j in range(6)] for s in [-1,1]]
bridge=[(x,x%2) for x in range(-4,5)]
barrier=[(1-y%2,y) for y in range(-4,5)]
def used(path,primary):
    out=set()
    for a,b in zip(path,path[1:]):
        c=tile(a,b)
        assert set(ends(c,primary))=={a,b}
        out.add(c)
    return out
green=set().union(*(used(p,True) for p in paths))
violet=set().union(*(used(p,False) for p in dual))
assert green.isdisjoint(violet) and (green|violet) <= E-T
assert used(bridge,True)<=T and used(barrier,False)<=T
assert all(p[0] in square(m) and p[-1] in rim for p in paths+dual)
# All other exterior tiles use their even (primary) diagonal.
def check(opened):
    A=E-violet if opened else E-violet-T
    links={v:set() for v in square(n+1)}
    for c in A:
        u,v=ends(c,True)
        links[u].add(v)
        links[v].add(u)
    def reach(a):
        seen={a}
        work=[a]
        while work:
            for b in links[work.pop()]:
                if b not in seen:
                    seen.add(b)
                    work.append(b)
        return frozenset(seen)
    assert (paths[1][-1] in reach(paths[0][-1]))==opened
    return len({reach(u) for u in rim})
off,on=check(False),check(True)
assert off>on
print('Primary boundary components including isolated vertices:',off,'closed,',on,'open.')

def pt(z):
    return (270+24*z[0],255-24*z[1])
def draw(opened):
    title='Inner tiles open' if opened else 'Inner tiles closed'
    out=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 540 548" role="img" aria-label="{title}. Two green arms reach the left and right boundaries. Violet arms extend vertically.">']
    def rect(k,fill,ink,dash):
        x,y=pt((-k,k))
        out.append(f'<rect x="{x}" y="{y}" width="{48*k}" height="{48*k}" fill="{fill}" stroke="{ink}" stroke-dasharray="{dash}" stroke-width="1.7"/>')
    def line(path,color,width,dash='',alpha=1):
        xy=' '.join('%s,%s'%pt(v) for v in path)
        out.append(f'<polyline points="{xy}" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" stroke-linecap="round" stroke-dasharray="{dash or "none"}" opacity="{alpha}" fill="none"/>')
    def dot(z,col):
        x,y=pt(z)
        out.append(f'<circle cx="{x}" cy="{y}" r="5.5" stroke="white" stroke-width="2" fill="{col}"/>')
    G,V='#00685a','#793f98'
    rect(n+1,'#f1f3f1','#b6c4c2','none')
    rect(n,'#fafbf9','#718683','5 4')
    rect(m,'#e0f4ed' if opened else '#f0e6f6','#786c7f','none')
    for c in sorted(E):
        primary=c not in violet and (opened or c not in T)
        line(ends(c,primary),G if primary else V,1.3,alpha=.24 if c in T else .13)
    for ps,col in [(paths,G),(dual,V)]:
        for path in ps:
            line(path,col,5)
            dot(path[0],col)
            dot(path[-1],col)
    line(bridge if opened else barrier,G if opened else V,5,'7 6')
    for path in paths+dual:dot(path[0],G if path in paths else V)
    out.append(f'<text x="270" y="506" text-anchor="middle" fill="{G if opened else V}" font-family="system-ui,sans-serif" font-size="19" font-weight="600">{title}</text>')
    out.append(f'<text x="270" y="532" text-anchor="middle" font-family="system-ui,sans-serif" fill="#294643" font-size="17">{on if opened else off} primary clusters meet the outer rim</text></svg>')
    Path('open.svg' if opened else 'closed.svg').write_text('\n'.join(out)+'\n')
draw(False)
draw(True)
