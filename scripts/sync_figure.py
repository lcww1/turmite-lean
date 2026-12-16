"""Draw the observed three crossing paths from the audited joint phases."""
from pathlib import Path
from sys import argv

from summarize_records import read, require

def figure(folder):
    selected = {50136824620,50136828412,50136851892}
    rows = [r for r in read(folder/"sync_edges.csv") if r["clock"] in selected]
    require(len(rows) == 3, "anchor")
    ink,muted = "#132D42","#476276"
    blue,green,gold = "#175CA6","#086A59","#994817"
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1060" height="581" viewBox="0 0 1060 581">',
           '<title>Three crossings at the north boundary</title>',
           '<desc>The arrow goes east from (−10,16) to (−9,16). A fold is followed by a return from the second ring and a departure into it.</desc>']

    def rect(x,y,w,h,fill,r=0):
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{fill}"/>')

    def text(x,y,s,size=18,c=ink,bold=400,anchor="start"):
        svg.append(f'<text x="{x}" y="{y}" font-family="Arial, sans-serif" font-size="{size}" '
                   f'font-weight="{bold}" fill="{c}" text-anchor="{anchor}">{s}</text>')

    rect(0,0,1060,581,"#F4F7FA",14)
    text(30,44,"One edge, two second-ring sites",31,ink,700)
    text(30,76,"LLRR   /   Gap area 3,830,724   /   Eastward crossings at y = 16",18,muted)
    for yy,label,c in [(209,"Ring two",blue),(284,"Ring one",muted),(359,"Core",green)]:
        text(30,yy+6,label,17,c,700)
    for j,r in enumerate(rows):
        require((r["x"],r["y"],r["d"])==(-10,16,1),"wrong edge")
        a,b = r["px"]//2,r["py"]//2
        l=135+302*j
        cx=l+140
        x1,x2=cx-64,cx+64
        y1,y2=209+150*a,209+150*b
        c = [muted,green,blue][j]
        rect(l,103,281,389,"#FFFFFF",10)
        text(cx,135,["Interior fold","Return to core","Exit to ring two"][j],20,c,700,"middle")
        text(cx,164,f'Clock {r["clock"]:,}',16,muted,400,"middle")
        for y,col in [(209,"#DDEBFA"),(284,"#E9EFF3"),(359,"#D8F0E8")]:
            rect(l+14,y-24,253,48,col,5)
        svg.append(f'<path d="M{x1} {y1}V284H{x2}V{y2}" fill="none" stroke="{ink}" '
                   'stroke-width="5" stroke-linecap="round" stroke-linejoin="round"/>')
        svg.append(f'<path d="M{cx+10} 284l-17 -10v20Z" fill="{ink}"/>')
        for x,yy in [(x1,284),(x2,284)]:
            svg.append(f'<circle cx="{x}" cy="{yy}" r="7" fill="{ink}"/>')
        svg.append(f'<circle cx="{x1}" cy="{y1}" r="9" fill="white" stroke="{ink}" stroke-width="4"/>')
        svg.append(f'<path d="M{x2} {y2}l-10 {18 if not b else -18}h20Z" fill="{ink}"/>')
        for x,coord in [(x1,"−10"),(x2,"−9")]:
            text(x,407,"x = "+coord,15,muted,400,"middle")
        text(cx,445,f'Earlier reads    ({r["vx"]}, {r["vy"]})',18,ink,700,"middle")
        text(cx,472,"Turns    "+("L","R")[a]+" "+("L","R")[b],17,c,700,"middle")
    text(30,532,"A shift of two reads flips one rotor. A shift of four preserves it.",21,ink,700)
    text(30,559,"Relative to the fold, the middle crossing flips the second rotor and the last crossing flips the first.",18,muted)
    svg.append("</svg>")
    (folder/"sync_anchor.svg").write_text("\n".join(svg)+"\n")

if __name__=="__main__":
    figure(Path(argv[1]))
