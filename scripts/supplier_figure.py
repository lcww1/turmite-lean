"""Boundary assignment in the exceptional gap, with the core rebuilt from the tape."""
from collections import Counter, defaultdict
from pathlib import Path
import sys

from summarize_records import read, require
from sync_certificate import M, load, step


def draw(ev, folder):
    _, _, core, _, freq, _ = load(ev)
    def shell(xs):
        return {step(x,d) for x in xs for d in range(4) if 1<=freq[step(x,d)]<=32}
    inner = shell(core)
    outer = shell(inner)-inner
    source = {r["piece"]:(r["x"],r["y"]) for r in read(folder/"spread_laps.csv") if r["area"]==M}
    chosen, by_lap = {},defaultdict(Counter)
    for r in read(folder/"spread_sites.csv"):
        if r["area"]!=M:
            continue
        z = r["x"], r["y"]
        require(z not in chosen and z in (inner if r["layer"]==1 else outer),"assignment")
        chosen[z] = r["piece"]
        by_lap[r["piece"]][r["layer"]] += 1
    special = (0,2)
    first = [j for j in sorted(source) if source[j]==special]
    require(len(first)==7 and len(chosen)==196 and all(sum(c.values())==14 for c in by_lap.values()),"loads")
    navy,grey,blue,teal = "#152d41","#42596c","#1d54b7","#087665"
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="790" viewBox="0 0 1120 790">',
           '<title>Seven return laps of one supplier account for 98 sites</title>',
           '<desc>Two light rings surround the heavy core. Blue marks the 98 sites allotted to seven laps through (0,2). Green marks 98 sites allotted to the other five suppliers.</desc>']
    def rect(x,y,w,h,c,r=0):
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{c}"/>')
    def label(x,y,s,size=16,color=navy,weight=400,anchor="start"):
        svg.append(f'<text x="{x}" y="{y}" font-family="Arial, sans-serif" font-size="{size}" '
                   f'fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>')
    def dot(x,y,r,c):
        svg.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>')
    def xy(z):
        return 283+15*z[0],377-15*z[1]
    rect(0,0,1120,790,"#f5f8fc",12)
    label(32,43,"Seven laps through one supplier reach 98 distinct boundary sites",31,navy,700)
    label(33,74,"Blank LLRR   /   Opening area 3,830,724   /   14 selected laps, 14 sites each",18,grey)
    rect(24,98,518,590,"#ffffff",12)
    for z in sorted(core):
        x,y = xy(z)
        rect(x-7,y-7,14,14,"#e3ebf2",1)
    for z in sorted(inner|outer):
        x,y = xy(z)
        c = "#a6b4c1" if z not in chosen else (blue if chosen[z] in first else teal)
        if z in inner:
            dot(x,y,6,c)
            if z not in chosen: dot(x,y,4,"white")
        else:
            rect(x-5,y-5,10,10,c,1)
            if z not in chosen: rect(x-3,y-3,6,6,"white")
    for z in sorted(set(source.values())):
        x,y = xy(z)
        dot(x,y,8,"#fff")
        dot(x,y,6,blue if z==special else teal)
        dot(x,y,2,"#fff")
    x,y = xy(special)
    rect(x+9,y-1,20,2,blue)
    rect(x+28,y-13,58,26,"#fff",4)
    label(x+57,y+6,"(0, 2)",17,blue,700,"middle")
    rect(564,98,532,590,"#ffffff",12)
    label(588,134,"Laps assigned to (0, 2)",23,navy,700)
    label(588,162,"Each lap visits the supplier twice.",17,grey)
    label(588,201,"Piece",16,grey,700)
    label(682,201,"Assigned sites",16,grey,700)
    label(989,201,"First",15,grey,700,"middle")
    label(1052,201,"Second",15,grey,700,"middle")
    for i,j in enumerate(first):
        y=236+44*i
        label(638,y+6,f"{j:,}",17,navy,700,"end")
        b=by_lap[j][1]
        for k in range(14):
            x=688+19*k
            if k<b: dot(x,y,6,blue)
            else: rect(x-5,y-5,10,10,blue,1)
        label(989,y+6,b,17,grey,400,"middle")
        label(1052,y+6,14-b,17,grey,400,"middle")
    rect(587,526,478,1,"#c9d6e1")
    for i,(c,s) in enumerate([(blue,"98 sites from (0, 2)"),(teal,"98 from the other five suppliers"),
                               ("#a6b4c1","13 remaining sites in the two rings")]):
        y=559+35*i
        dot(598,y,7,c)
        if i==2: dot(598,y,5,"white")
        label(617,y+6,s,17,navy)
    label(588,665,"109 first-ring sites + 87 second-ring sites = 196",18,navy,700)
    dot(42,725,6,navy)
    label(58,731,"First ring",16,grey)
    rect(161,720,10,10,navy,1)
    label(182,731,"Second ring",16,grey)
    rect(306,718,14,14,"#d8e4ee",1)
    label(329,731,"Heavy core",16,grey)
    dot(458,725,6,navy)
    dot(458,725,2,"white")
    label(474,731,"Supplier",16,grey)
    label(32,766,"Colours identify the supplier assigned to each site. The ant may visit that site on other laps too.",16,grey)
    svg.append("</svg>")
    (folder/"spread_map.svg").write_text("\n".join(svg)+"\n")


if __name__=="__main__":
    draw(Path(sys.argv[1]),Path(sys.argv[2]))
