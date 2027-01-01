from pocket import sample
from collections import Counter
from pathlib import Path

def board(path):
    turns = {}
    tiles = Counter()
    for (x,y),(X,Y) in zip(path,path[1:]):
        a,b = int((x+X)/2//1), int((y+Y)/2//1)
        z = complex(x-a-.5,y-b-.5)
        w = complex(X-a-.5,Y-b-.5)
        t = (w/(-z)).imag
        assert abs(t)==1 and turns.setdefault((a,b),t) == t
        tiles[a,b] += 1
    return turns,tiles

def run(changes):
    # Entry through port -8. A changed sign is available only on a freed tile.
    x,y,h = -8,0,1j
    path = [(x+.5,0)]
    while y>=0:
        h *= 1j*(changes.get((x,y),turns[x,y]))
        path.append((x+.5+.5*h.real,y+.5+.5*h.imag))
        assert path[-1] in first and path[-1] not in path[:-1]
        x,y = x+int(h.real),y+int(h.imag)
    assert path[-1] == first[-1]
    return path

first = sample(5,10,3)[-8]
turns,tiles = board(first)
free = sorted(c for c,n in tiles.items() if n==2)
assert run({}) == first
second = run({(0,5):-1})
assert len(free)==20 and tiles[0,5]==2 and turns[0,5]==1
assert len(second)==51 and second == first[:24]+first[56:]
assert len(first)==83 and first[-1]==(7.5,0)
print('Port -8 to port 7. Double tiles',len(free))
print('Tile (0,5) now R instead of L. Upper lengths',len(first)-1,len(second)-1)
print('Full lengths',2*(len(first)-1),2*(len(second)-1))
out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 810 500" role="img">',
       '<title>A shortcut on the second lap</title>',
       '<desc>Both upper arcs run from port minus eight to port seven. A single fresh right turn detaches a loop.</desc>',
       '<rect width="810" height="500" fill="#fcfaf4" rx="16"/>']
def point(x,y):return f'{405+44*x:g},{434-44*y:g}'
def strand(p,c,w,extra=''):
    out.append('<polyline points="'+' '.join(point(*a) for a in p)+f'" fill="none" stroke="{c}" stroke-width="{w}" stroke-linecap="round" stroke-linejoin="round" {extra}/>')
def label(x,y,t,c):
    out.append(f'<text font-family="Helvetica,Arial,sans-serif" font-size="21" text-anchor="middle" x="{x}" y="{y}" fill="{c}">{t}</text>')
out.append('<rect x="405" y="170" width="44" height="44" rx="3" fill="#f7dc9f" stroke="#995a32" stroke-width="2"/>')
strand([(-8.5,0),(8.5,0)],'#526a78',2)
strand(first,'#af2454',3,'stroke-dasharray="5 6"')
strand(second,'#006d70',5)
for x in (75,735):
    out.append(f'<circle cx="{x}" cy="434" r="6" fill="#006d70"/>')
label(75,470,'−8','#183a4d')
label(735,470,'7','#183a4d')
label(640,84,'Loop left behind','#af2454')
strand([(4.5,7.9),(2.25,7.6)],'#af2454',1.5)
label(410,308,'Second lap','#006d70')
label(410,337,'50 upper moves','#006d70')
strand([(.4,4.3),(.5,4.95)],'#995a32',1.6)
label(404,264,'New turn','#995a32')
out.append('</svg>')
Path('shortcut.svg').write_text('\n'.join(out)+'\n')
