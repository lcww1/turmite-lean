"""Reproduce the diagram and read sequence in Attainment.lean with Python 3."""
from pathlib import Path

# Coordinates follow the paper. N, E, S, W are 0 through 3.
steps = [(0,1),(1,0),(0,-1),(-1,0)]
x, y, h = 0, 0, 0
rows = []
while y >= 0:
    assert len(rows) < 11
    turn = -1 if x in (0,1) and y in (0,1) else 1
    new = (h + turn) % 4
    rows.append((x,y,h,new,turn))
    dx,dy = steps[new]
    x,y,h = x+dx,y+dy,new
assert (x,y,h) == (1,-1,2)
assert len(rows) == 10
assert [j for j,(x,y,*_) in enumerate(rows) if y==0 and x in (0,1)] == [0,9]
assert sum(t for *_,t in rows[1:9]) == 4
assert ''.join("R" if t>0 else "L" for *_,t in rows) == "LRRLRRLRRL"
print("read   x   y   in  turn out   exterior sum")
s=0
for j,(x,y,h,k,t) in enumerate(rows):
    if 1 <= j <= 8:
        s+=t
    print(f"{j:4} {x:3} {y:3}    {'NESW'[h]}    {'R' if t>0 else 'L'}    {'NESW'[k]}    {s:3}")

parts = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 520 424" role="img" aria-labelledby="w-title w-desc">',
'<title id="w-title">An excursion with net turn four</title>',
'<desc id="w-desc">From home the path exits to the left, crosses over both home cells, then re-enters from the right. Six right and two left turns outside the shaded box give four net right turns.</desc>',
'<g font-family="system-ui,sans-serif" text-anchor="middle">',
'<rect width="520" height="424" fill="#fbfcfa"/>']
def txt(x,y,s,colour="#284848",size=17,bold=500):
    parts.append(f'<text x="{x}" y="{y}" fill="{colour}" font-size="{size}" font-weight="{bold}">{s}</text>')
def center(x,y):
    return 98+108*(x+1), 298-108*y
for x in range(-1,3):
    X,_=center(x,0)
    txt(X,18,str(x),size=15)
    for y in range(3):
        X,Y=center(x,y)
        if x==-1: txt(25,Y+6,str(y),size=15)
        fill = '#dae5e2' if y==0 and x in (0,1) else '#ffffff'
        parts.append(f'<rect x="{X-54}" y="{Y-54}" width="108" height="108" stroke="#abc3bc" fill="{fill}"/>')
parts.append('<rect x="152" y="244" width="216" height="108" fill="none" stroke="#365c5b" stroke-width="2.6"/>')
parts.append('<path d="M22 352H498" stroke="#365c5b" stroke-width="2.8" stroke-dasharray="8 5"/>')
txt(74,377,"mirror",size=16)
txt(206,410,"start",size=17,bold=650)
txt(314,410,"finish",size=17,bold=650)
parts.append('<path d="M206 389V352 M314 352V388" stroke="#416464" stroke-width="5"/>')
for j,(x,y,h,k,t) in enumerate(rows):
    X,Y=center(x,y)
    dx,dy=steps[h]
    ex,ey=steps[k]
    A,B=X-54*dx,Y+54*dy
    C,D=X+54*ex,Y-54*ey
    col=('#0a7061' if t>0 else '#ad431a') if 1 <= j <= 8 else '#416464'
    parts.append(f'<path d="M{A} {B} Q{X} {Y} {C} {D}" fill="none" stroke="{col}" stroke-width="6" stroke-linecap="round"/>')
    # Put labels in the corner opposite the bend.
    txt(X+24*(dx-ex), Y+6-24*(dy-ey),f"{j} {'R' if t>0 else 'L'}",col,19,700)
    # Arrowhead at the midpoint of each quadratic segment.
    U,V = X+13.5*(ex-dx),Y-13.5*(ey-dy)
    u,v=ex+dx,-ey-dy
    poly=' '.join(f"{U+a*u-b*v},{V+a*v+b*u}" for a,b in [(7,0),(-5,6),(-5,-6)])
    parts.append(f'<polygon points="{poly}" fill="{col}"/>')
parts.append('</g></svg>')
Path('excursion.svg').write_text('\n'.join(parts)+'\n')
