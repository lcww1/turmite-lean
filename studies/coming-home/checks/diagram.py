"""Draw the two exact upper paths, turning at side midpoints."""
from pathlib import Path
from collections import Counter
boxes=[tuple('ENESENESWS'),tuple('ENESES')]
delta={'E':(1,0),'N':(0,1),'W':(-1,0),'S':(0,-1)}
out=['''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 804 316" width="804" height="316" role="img" aria-labelledby="ttl description">
<title id="ttl">Leaving four right locks behind</title>
<desc id="description">On the left the ant takes a square detour, turning twice at column three. On the right it takes a shortcut. The four orange cells remaining after lap two are all locked right.</desc>
<rect width="804" height="316" fill="#f6f8f4" rx="12"/>
<path d="M402 22 V281" stroke="#ccd8d0"/>
<g font-family="Arial, Helvetica, sans-serif" fill="#133e38">''']
marks={}
for i,S in enumerate(boxes):
    x=y=0;d='N';seen=Counter();sweeps={};path='M 34 136'
    for t in S:
        seen[x,y]+=1
        sweep=1 if (d,t) in [('N','E'),('E','S'),('S','W'),('W','N')] else 0
        assert sweep==sweeps.setdefault((x,y),sweep)
        if (x,y) in marks:assert sweep==marks[x,y]
        dx,dy=delta[t]
        path+=f' A34 34 0 0 {sweep} {68*x+34+34*dx} {102-68*y-34*dy}'
        x+=dx;y+=dy;d=t
    assert (x,y)==(3,-1)
    for u,n in seen.items():
        if n==1:
            if u in marks:del marks[u]
            else:marks[u]=sweeps[u]
    out.append(f'<g transform="translate({31+402*i} 74)"><text y="-38" font-size="19" font-weight="bold">Lap {i+1} · {("Around the square","The shortcut")[i]}</text><text y="-15" font-size="15">{len(S)} upper moves · {len(marks)} locked pairs at return</text>')
    for x in range(5):
        for y in range(2):
            k=(x,y)
            color='#fee0b9' if k in marks else '#ffffff'
            out.append(f'<rect x="{x*68}" y="{68*(1-y)}" width="68" height="68" stroke="#aabdb4" fill="{color}"/>')
    if i==1:out.append('<circle cx="272" cy="68" r="34" stroke="#b36d30" stroke-width="4" stroke-dasharray="6 7" fill="none"/>')
    out.append(f'<path d="M-9 136 H349" stroke="#426f66" stroke-width="1.6" stroke-dasharray="6 4"/><path d="{path}" fill="none" stroke="#006257" stroke-width="6"/>')
    out.append('<path d="M34 150 V136 M238 136 V150" stroke="#006257" stroke-width="6"/><path d="M25 141 L34 126 L43 141 Z M229 148 L238 163 L247 148 Z M123 26 L137 34 L123 42 Z" fill="#006257"/><text x="34" y="182" text-anchor="middle" font-size="16">Home</text><text x="238" y="182" text-anchor="middle" font-size="16">Exit +3</text></g>')
assert len(marks)==4 and set(marks.values())=={1}
out.append('<rect x="194" y="280" width="18" height="18" fill="#fee0b9" stroke="#aabdb4"/><text x="220" y="295" font-size="15">Locked after this lap</text><rect x="421" y="280" width="18" height="18" fill="#fff" stroke="#aabdb4"/><text x="447" y="295" font-size="15">Free after this lap</text></g></svg>')
Path('square.svg').write_text('\n'.join(out)+'\n')
