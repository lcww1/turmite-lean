from pathlib import Path
import markdown, json

data = json.loads(Path("cycles.json").read_text())


def picture(c):
    _, q, d = c
    a = q[0][2]
    b = q[-1][2]
    assert (d == 2 and b >= a) or (d == -2 and b <= a)
    sign = 1 if d == 2 else -1
    x, y = (0, 2) if sign == 1 else (2, 0)
    cells = [(x, y)]
    for (l, r, _), (m, s, _) in zip(q, q[1:]):
        dy = sign * (r != s)
        dl = (m - l + 4) % 8 - 4
        dx = dy - dl
        assert (dx, dy) in [(sign, 0), (0, sign)]
        x += dx
        y -= dy
        cells.append((x, y))
    assert len(q) == 5 and (x - cells[0][0], cells[0][1] - y) == (d, d)
    spots = [(60 + 125 * i, 46 + 98 * j) for i, j in cells]
    lines = " ".join(f"{x},{y}" for x, y in spots)
    svg = '<svg viewBox="0 0 370 290" role="img" aria-label="Four-step path. Labels give visit ranks.">'
    svg += "".join(
        f'<path d="M60 {46 + 98 * i}h250M{60 + 125 * i} 46v196" stroke="#d0dbdd"/>'
        for i in range(3)
    )
    svg += f'<polyline points="{lines}" stroke="#1c6368" fill="none" stroke-width="4"/>'
    for i, ((x, y), (_, _, rank)) in enumerate(zip(spots, q)):
        color = "#b34420" if i == 4 else "#17656b" if i else "#172e42"
        svg += f'<circle cx="{x}" cy="{y}" r="21" fill="{color}"/><text x="{x}" y="{y + 6}" text-anchor="middle" font-size="17" fill="white">{rank}</text><text x="{x}" y="{y + 37}" text-anchor="middle" font-size="12" fill="#425469">{["Start", "+1", "+2", "+3", "Finish"][i]}</text>'
    svg += "</svg>"
    band = min(l for l, r, _ in q) if {l for l, r, _ in q} != {0, 7} else 7
    return dict(svg=svg, a=a, b=b, d=d, band=band)


D = []
for rec in data:
    C = [picture(t) for t in rec["conflicts"]]
    assert len(C) == rec["total"]
    for j in range(8):
        assert sum(t["band"] == j for t in C) == rec["minima"][j // 2][j % 2]
    D.append(dict(case=rec["case"], rows=rec["rows"], paths=C))
body = markdown.markdown(
    Path("README.md").read_text(), extensions=["tables", "fenced_code"]
)
panel = """<div class="panel">
<div class="controls"><label>Cycle <select id="case"></select></label><label>Failed start <select id="path"></select></label></div>
<div class="grid"><div id="pic"></div><div class="desc" aria-live="polite"><div class="over" id="origin"></div><div id="route"></div><p id="summary"></p><div id="band"></div></div></div>
</div>"""
assert "<!--viewer-->" in body
body = body.replace("<!--viewer-->", panel)
page = (
    """<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Four steps rule out 114 · LRRRL</title>
<style>
body{margin:0;background:#edf2f1;color:#172e42;font:17px/1.58 system-ui}
main{max-width:860px;margin:auto;padding:36px clamp(16px,5vw,68px) 70px;background:white;border-top:7px solid #17656b}
h1,h2{font:600 2.5em/1.16 Georgia,serif;letter-spacing:-.02em}h2{font-size:1.63em;margin-top:1.5em}
a,strong{color:#125b60}table{border-collapse:collapse;font-size:.9em;display:block;overflow:auto}th,td{padding:7px 14px;border-bottom:1px solid #cedbdb;text-align:left;white-space:nowrap}th{background:#e4eeeb}
pre,code{font:14px/1.6 ui-monospace,monospace}pre{background:#f3f7f6;padding:12px;overflow:auto}
.panel{border:1px solid #cedbdb;margin:1em 0 1.5em;background:#f5f9f7}
.controls{display:flex;flex-wrap:wrap;gap:12px 24px;padding:16px;background:#e4eeeb;color:#234d50;font-weight:600;font-size:15px}
select{background:white;font:inherit;color:#124247;border:1px solid #8faead;padding:5px;border-radius:4px;margin-left:4px;max-width:100%}
.grid{display:grid;grid-template-columns:1fr 1fr;align-items:center;gap:10px;padding:12px}.desc{padding:10px 16px}
.over{font-size:13px;letter-spacing:.08em;text-transform:uppercase;color:#125b60;font-weight:600}
#route{font:600 22px Georgia,serif;margin-top:.55em}#band{font-size:14px;color:#526474}
svg{width:100%;max-height:290px} @media(max-width:680px){body{font-size:15px}.grid{display:block}h1{font-size:2.2em}select{margin-left:0}label{display:grid}}
</style><main>"""
    + body
    + """</main><script>
const D="""
    + json.dumps(D, ensure_ascii=False)
    + """;
const get=id=>document.getElementById(id), cs=get("case"),ps=get("path");
for(const c of D)cs.add(new Option(c.case+" · "+c.rows.join(" → "),c.case-1));
function draw(){
 const z=D[+cs.value],p=z.paths[+ps.value];
 get("pic").innerHTML=p.svg;
 get("route").textContent="Visit "+p.a+" → visit "+p.b;
 get("origin").textContent="Row "+z.rows[Math.floor(p.band/2)]+" · "+(p.band%2?"Deep":"Shallow")+" pair";
 get("summary").textContent=p.d<0?"The endpoint is one translate behind. Its visit rank must exceed "+p.a+". The forced rank is "+p.b+".":"The endpoint is one translate ahead. Its visit rank must be below "+p.a+". The forced rank is "+p.b+".";
 get("band").textContent="The labels give visit ranks at the five sites. The times underneath are in ant steps.";
}
function change(){ps.options.length=0;let l=D[+cs.value].paths.length;for(let i=0;i<l;i++)ps.add(new Option((i+1)+" of "+l,i));draw()}
cs.onchange=change;ps.onchange=draw;cs.value="4";change();
</script></html>"""
)
Path("FourStep.html").write_text(page)
