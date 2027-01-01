"""Generate the figure locally with Python 3 and the literal wheel simulation."""
from pathlib import Path
from check import trial
from contextlib import redirect_stdout
from io import StringIO

panels=[]
def observe(k,total,seen,pending):
    if k not in (32,256,2000):return
    assert set(pending)<=set(seen)
    assert all(-8<=x<=15 and 0<=y<18 for x,y in seen)
    assert (total,len(seen),len(pending))=={32:(344,29,14),256:(4112,124,46),2000:(27744,281,112)}[k]
    p=[f'<g transform="translate({len(panels)*270+8},0)">',
       f'<text x="0" y="27" font-size="19" font-weight="bold" fill="#153f3d">{k:,} laps</text>',
       f'<text x="0" y="50" font-size="15" fill="#415d5d">{len(seen)} visited · {len(pending)} locked</text>']
    for y in range(18):
        for x in range(-8,16):
            u,v=(x+8)*10,62+(17-y)*10
            color='#b34b23' if (x,y) in pending else '#379488' if (x,y) in seen else '#eaf0ef'
            p.append(f'<rect x="{u}" y="{v}" width="9" height="9" fill="{color}"/>')
    p.append('<path d="M0 243H239" stroke="#405658" stroke-width="1.7"/><path d="M84.5 246l-5 8h10z" fill="#133c38"/>')
    p.append('</g>')
    panels.append(''.join(p))
with redirect_stdout(StringIO()):
    trial(3,5,2000,observe)
assert len(panels)==3
header='<svg xmlns="http://www.w3.org/2000/svg" role="img" aria-label="At 32, 256 and 2000 laps there are 29, 124 and 281 upper cells visited, of which 14, 46 and 112 are locked" viewBox="0 0 800 304" font-family="Arial,sans-serif">'
key='<g font-size="16" fill="#234848"><rect x="8" y="276" width="12" height="12" fill="#379488"/><text x="26" y="287">Visited and free</text><rect x="182" y="276" width="12" height="12" fill="#b34b23"/><text x="201" y="287">Locked</text><path d="M307 276l-6 11h12z" fill="#133c38"/><text x="321" y="287">Home</text><text x="787" y="287" text-anchor="end" fill="#53726e">R share 3/5 · free start</text></g>'
Path("range.svg").write_text(header+''.join(panels)+key+'</svg>\n')

# Local geometry, with north up and the mirror at the bottom of row zero.
def svg(name, label, width, height, inside):
    Path(name+'.svg').write_text(f'<svg xmlns="http://www.w3.org/2000/svg" role="img" aria-label="{label}" viewBox="0 0 {width} {height}" font-family="Arial,sans-serif" fill="#173f3b" font-size="16"><rect width="{width}" height="{height}" rx="10" fill="#f1f6f4"/>'+inside+'</svg>\n')
def line(d,color='#08695c',w=4):
    return f'<path d="{d}" stroke="{color}" fill="none" stroke-width="{w}" stroke-linecap="round"/>'
def label(x,y,s):
    return f'<text x="{x}" y="{y}" text-anchor="middle">{s}</text>'
def dot(x,y):
    return f'<circle cx="{x}" cy="{y}" r="5.2" fill="#bb4c21"/>'
red='#b84d25'
box='<rect x="0" y="0" width="100" height="100" fill="white" stroke="#6f8884" stroke-width="1.6"/>'
north=line("M50 119V100 M44 111L50 102L56 111")
right=box+north+line("M50 100A50 50 0 0 1 100 50H119M110 44L119 50L110 56")+dot(100,100)
left=box+north+line("M50 100A50 50 0 0 0 0 50H-19M-10 44L-19 50L-10 56")+line("M100 100L0 0M29 46L27 27L46 29",red,2.8)+dot(100,100)+dot(0,0)
svg('corners','On R the tracked corner stays fixed. On L it crosses the odd diagonal.',440,196,
    '<g transform="translate(59,25)">'+right+'</g><g transform="translate(277,25)">'+left+'</g>'+
    label(110,174,'R · corner stays')+label(327,174,'L · corner moves'))
west=box+'<g transform="translate(100,0)">'+box+'</g>'+line('M-38 100H238','#516b6a',1.7)
west+=line('M150 120V100A50 50 0 0 1 200 50H220M211 44L220 50L211 56')
west+=line('M150 -19V0A50 50 0 0 1 100 50A50 50 0 0 0 50 100V120M44 111L50 120L56 111',red)
west+=line('M110 44L101 50L110 56',red,3)
west+=label(50,-14,'West')+label(179,-14,'Home')+label(30,30,'L')+label(172,30,'R')
svg('west','A first right turn goes east. The second right turn goes west and a left turn there exits.',400,209,
    '<g transform="translate(100,51)">'+west+'</g>'+label(150,195,'Left exit')+label(250,195,'Start')+label(33,156,'Mirror'))
