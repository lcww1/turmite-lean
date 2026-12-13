"""Render the GitHub figure directly from the late gap's line records."""
import csv
import sys
from collections import Counter
from pathlib import Path

colors = ["#edf1f4", "#cdece5", "#89d7c4", "#45b9a8", "#158b88", "#146171", "#153651"]
labels = ["0", "1–3", "4–9", "10–19", "20–39", "40–79", "80+"]
limits = [1, 4, 10, 20, 40, 80]
ink = "#132f45"
muted = "#4a6477"


def render(data, dest):
    cells, sums, times = Counter(), Counter(), Counter()
    with data.open(newline="") as f:
        for row in csv.DictReader(f):
            i, k, a, g = int(row["piece"]), int(row["coordinate"]), row["axis"], int(row["gain"])
            cells[a, i//5000, k//100] += g
            sums[a] += g
            times[i//5000] += g
    if sums != {"x": 3628, "y": 1564} or times.most_common(1) != [(18, 564)]:
        raise ValueError("Expected the 2,538,664-site gap")
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1160" height="812" '
           'viewBox="0 0 1160 812" role="img" aria-labelledby="title desc">',
           '<title id="title">Where the late gap set outward records</title>',
           '<desc id="desc">Net record gain by consecutive blocks of 5,000 lap pieces and '
           '100 adjacent coordinates. Columns contribute 3,628 units and rows 1,564. '
           'The largest joint time block begins at piece 90,000.</desc>',
           '<rect width="1160" height="812" fill="white"/>',
           '<g font-family="Helvetica Neue,Arial,sans-serif">']

    def text(x, y, label, size=15, col=muted, weight=400, anchor="start"):
        svg.append(f'<text x="{x}" y="{y}" fill="{col}" font-size="{size}" '
                   f'font-weight="{weight}" text-anchor="{anchor}">{label}</text>')

    def rect(x, y, w, h, fill, desc=""):
        tip = f'<title>{desc}</title>' if desc else ""
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{fill}">{tip}</rect>')

    text(32, 40, "Where the late gap set outward records", 28, ink, 700)
    text(32, 71, "Opening area 2,538,664    /    847 contributing pieces    /    5,192 units of gain", 17)
    text(32, 115, "Gain per cell", 16, ink, 600)
    for j, label in enumerate(labels):
        left = 161 + 100*j
        rect(left, 98, 22, 20, colors[j])
        text(left+30, 114, label, 15, ink)
    x0, w, h = 140, 25, 21
    for a, top, hi, header in [("x", 179, 1, "Column x   ·   Horizontal departures"),
                               ("y", 483, 4, "Row y   ·   Vertical departures")]:
        text(32, top-17, header, 18, ink, 600)
        text(1114, top-17, f"{sums[a]:,} units", 17, ink, 600, "end")
        for j in range(10):
            low = (hi-j)*100
            y = top+j*h
            label = f"{low} to {low+99}".replace("-", "−")
            text(x0-11, y+15, label, 13, muted, 400, "end")
            for i in range(39):
                v = cells.pop((a, i, hi-j), 0)
                fill = colors[sum(v >= t for t in limits)]
                stop = min(5000*i+4999, 194006)
                tip = f"{a} {label}, pieces {i*5000:,} to {stop:,}, gain {v}"
                rect(x0+i*w, y, w-1, h-1, fill, tip)
        rect(x0, top+(hi+1)*h-1, 39*w-1, 1, "#526c78")
        for i in range(0, 39, 5):
            text(x0+w*i, top+232, f"{i*5000:,}", 14, muted, 400, "middle")
        rect(x0+18*w, top-5, w-1, 3, "#d45a20")
    if cells:
        raise ValueError("Unplotted records")
    text(32, 749, "Lap piece at left edge of bin", 15, ink, 600)
    rect(300, 736, 19, 4, "#d45a20")
    text(329, 749, "Pieces 90,000–94,999 contributed 564 units across both panels.", 16, ink)
    text(32, 778, "Each cell sums gains over 100 coordinates and 5,000 pieces. The last bin ends at piece 194,006.", 15)
    text(32, 799, "Blank LLRR   /   record_lines.csv   /   All 2,091 line records, including the closing partial lap", 13)
    dest.write_text("\n".join(svg+['</g>', '</svg>'])+"\n")


if __name__ == "__main__":
    render(Path(sys.argv[1]), Path(sys.argv[2]))
