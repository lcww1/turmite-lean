"""Plot actual first-ring cells and matched second-ring destinations."""
from collections import Counter
from html import escape
from pathlib import Path
import sys

from summarize_records import read, require

AREA = 3830724


def draw(path):
    first = {(r["x"], r["y"]): r for r in read(path/"ring_sites.csv") if r["area"] == AREA}
    matched = [(r["x"], r["y"]) for r in read(path/"ring_choices.csv")]
    require(len(first) == 113 and len(set(matched)) == 89 and first.keys().isdisjoint(matched),
            "disjoint map")
    shade = {"first": "#617180", "out": "#A6401D", "back": "#1E58AC", "both": "#007568"}
    ink, soft = "#122D3A", "#455967"
    parts = ['<svg xmlns="http://www.w3.org/2000/svg" width="1060" height="814" viewBox="0 0 1060 814">',
             '<title>LLRR boundary at opening area 3,830,724</title>',
             '<desc>113 first-ring sites and 89 assigned second-ring sites. '
             '21 sites require an outward edge, 21 require a return edge and 47 permit both.</desc>',
             '<rect width="1060" height="814" rx="14" fill="#F8FAFB"/>']

    def label(x, y, s, size=18, colour=ink, weight=400, align="start"):
        parts.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{colour}" '
                     f'font-weight="{weight}" text-anchor="{align}" '
                     f'font-family="Arial, sans-serif">{escape(str(s))}</text>')

    def line(x, y, u, v, colour="#D8E1E6", width=1):
        parts.append(f'<path d="M{x} {y} L{u} {v}" fill="none" stroke="{colour}" stroke-width="{width}"/>')

    def box(x, y, w, h, fill, radius=2):
        parts.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{radius}" fill="{fill}"/>')

    def symbol(x, y, kind):
        if kind == "first":
            box(x-7, y-7, 14, 14, shade[kind])
        elif kind == "both":
            parts.append(f'<circle cx="{x}" cy="{y}" r="7" fill="{shade[kind]}"/>')
        else:
            sign = 1 if kind == "out" else -1
            parts.append(f'<path d="M{x} {y-8*sign}l8 {14*sign}h-16Z" fill="{shade[kind]}"/>')

    def point(x, y):
        return 320+18*x, 434-18*y

    label(38, 45, "Where the second ring can be reached", 31, ink, 700)
    label(39, 76, "LLRR   /   Opening area 3,830,724   /   Physical lattice coordinates", 18, soft)
    box(55, 114, 480, 640, "#FFFFFF", 6)
    for x in range(-14, 12):
        px, _ = point(x, 0)
        line(px, 116, px, 752, "#A2B3BC" if x == 0 else "#E6EDF0")
        if x % 5 == 0:
            label(px, 775, x, 15, soft, align="middle")
    for y in range(-17, 18):
        _, py = point(0, y)
        line(57, py, 533, py, "#A2B3BC" if y == 0 else "#E6EDF0")
        if y % 5 == 0:
            label(42, py+5, y, 15, soft, align="end")
    label(526, 775, "x", 16, soft)
    label(36, 122, "y", 16, soft)
    for xy in first:
        symbol(*point(*xy), "first")
    categories = Counter()
    for x, y in matched:
        options = set()
        for i, (dx, dy) in enumerate(((0,1),(1,0),(0,-1),(-1,0))):
            if (x+dx,y+dy) in first:
                options.add("out" if i%2 == (x+y)%2 else "back")
        require(options, "missing first neighbour")
        k = "both" if len(options) == 2 else next(iter(options))
        categories[k] += 1
        symbol(*point(x,y), k)
    require(categories == {"both":47,"out":21,"back":21}, "port split")
    x, y = point(7,3)
    box(x-3,y-3,6,6,"#FFFFFF",1)
    line(x-9,y,x-72,y,ink,1.3)
    label(x-77,y+5,"(7, 3)",15,ink,600,"end")
    label(580,141,"The 202 sites used in the bound",24,ink,700)
    symbol(590,180,"first")
    label(616,186,"113 first-ring sites",20,ink,600)
    label(580,231,"89 matched second-ring sites",20,ink,600)
    label(580,257,"Allowed directions across the ring boundary",16,soft)
    for i,(k,caption) in enumerate((("out","21   outward only"),("back","21   return only"),("both","47   either direction"))):
        symbol(590,294+i*34,k)
        label(616,300+i*34,caption,19,shade[k],600)
    label(580,407,"The seven unassigned second-ring sites",17,soft)
    label(580,431,"and the heavy component are omitted.",17,soft)
    line(580,461,1018,461)
    label(580,502,"Why both directions matter",23,ink,700)
    label(580,538,"The square test needs 83 more sites.",18,ink)
    label(580,565,"Each direction alone can supply at most",18,ink)
    label(580,592,"96 − 21 = 75, even with all edges in use.",18,ink)
    box(580,624,433,114,"#E5EEF2",9)
    label(600,657,"32 immediate returns at (7, 3)",19,ink,700)
    label(600,689,"All four neighbours are heavy, so every",17,soft)
    label(600,713,"turn at this light site leads back inside.",17,soft)
    parts.append("</svg>")
    (path/"ring_map.svg").write_text("\n".join(parts)+"\n")


if __name__ == "__main__":
    draw(Path(sys.argv[1]))
