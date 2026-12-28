"""Create a standalone illustrated summary from the compact CSVs."""
from pathlib import Path
import csv
root=Path(__file__).resolve().parents[1]
def data(p):
 with (root/'evidence'/p).open() as f:return list(csv.DictReader(f))
rows=''
for a in data('survival.csv'):
 r=int(a['R']); y=r-21; n=r-26; extra=int(a['extraCells'])
 line=''
 for v in range(y+1,y-2*n-3,-1):
    c=0 if v in (y+1,y-2*n-2) else 2 if extra and 31-r<=v<=r-26 else 1
    line+=f'<i class="c{c}" title="y = {v} · colour {c}"></i>'
 rows+=f'<div class="s"><b>{r} → {r+1}</b><div class="blocks">{line}</div><span>{extra or "–"}</span></div>'
gates=''
for a in data('gates.csv'):
 d=int(a['cut']);v=int(a['startReserve']);m=int(a['leastReserve']);n=int(a['elapsed'])
 gates+=f'<tr><td>{d}</td><td><div class="bar" style="width:{v/2.2:.3f}%"><b style="width:{m/v*100:.2f}%"></b></div></td><td>{v}</td><td>{m}</td><td>{n:,}</td></tr>'
doc="""<!DOCTYPE html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Three records and a proof about first crossings</title>
<style>
*{box-sizing:border-box}body{margin:auto;padding:32px 20px 70px;max-width:885px;background:#f7f5ee;color:#142e33;font:17px/1.52 system-ui;font-variant-numeric:tabular-nums}h1,h2{font-family:Georgia,serif;line-height:1.09;font-weight:500;letter-spacing:-.025em}h1{font-size:clamp(37px,6vw,64px);margin:24px 0 8px}h2{font-size:32px;margin-top:32px}small,header,footer{font-size:14px;color:#47616a}p{max-width:74ch}section{padding:15px 0;border-bottom:1px solid #ccc9bf}strong,a{color:#006358}summary{cursor:pointer;font-weight:600;padding:10px 0}table{width:100%;font-size:14px;border-collapse:collapse}th,td{text-align:right;border-bottom:1px solid #dddcd4;padding:5px 3px}td:first-child,th:first-child{text-align:left}.s,.blocks{display:flex;align-items:center;gap:2px}.s{font-size:12px;margin:.3rem 0}.s b{width:61px}.s span{width:25px;text-align:right}.blocks{flex:1}.blocks i{width:1.9%;height:12px}.c0{background:#dad9d2}.c1,.bar b{background:#00776b}.c2,.bar{background:#e49842}.bar,.bar b{height:11px;display:block}.bar{min-width:3px}.chart{padding:12px;background:white;border-radius:10px;overflow:auto}.chart>div{min-width:410px}.g td:nth-child(2){width:48%}.g{min-width:420px}.k{font-size:13px;letter-spacing:.08em;text-transform:uppercase;font-weight:bold;color:#006358}footer{padding-top:20px}
</style><header>Liam Welsh · Research note · 28 December 2026</header>
<h1>Three new records on the west edge</h1>
<p>Two questions for two different starting phases. How long did the next layer take in <b>LRRLL</b>? When can the exterior run out of credit in <b>LLRRL</b>?</p>
<section><div class=k>LRRLL · 1.5 trillion moves completed</div>
<h2>Layer 22 arrived at move<br>1,437,477,716,149</h2>
<p>The closest forecast was early by <strong>0.009695%</strong>. CPU and GPU agreed across all 715,256 new blocks. An independent replay confirmed the qualifying visit at (−6, −22), heading north on colour 4.</p>
<table><tr><th>Forecast</th><th>Predicted move</th><th>Actual vs forecast</th></tr>
<tr><td>Same rule</td><td>1,437,338,365,660</td><td>+0.0097%</td></tr><tr><td>Four other phases</td><td>1,436,271,604,132</td><td>+0.0840%</td></tr><tr><td>LLRRL threshold</td><td>1,441,280,410,894</td><td>−0.2638%</td></tr></table>
<p>All three met the 1% target. The next threshold, layer 23, stands at 960,290 of 1,803,551 visits. The same-rule estimate puts it near <b>2.817 trillion</b>.</p></section>
<section><div class=k>LRRLL · 18 westward advances</div>
<h2>One extra visit leaves the turn intact</h2>
<p>Radii 48, 49 and 50 first appeared at (−48, 27), (−49, 28) and (−50, 29). The forecast for 48 held through the first changed turn at offset 86 and changed position at 87.</p>
<p>Each row shows the outer column just before the final approach, from top to bottom. <strong>Green</strong> cells stayed at 1. <b style="color:#995000">Orange</b> cells were revisited once, changing to 2. Both turn right. Grey marks the two bounding zeros. The number on the right counts revisited cells.</p>
<div class=chart><div>STRIPS</div></div>
<p>In 13 transitions every prepared cell was left alone. The other five contained a single intervening pass. Lean proves that either pattern suffices given a west-facing return at the top and clear space ahead. The return itself remains unexplained.</p>
<details><summary>Test for the next landing</summary><p>The intact column x = −50 contains 50 ones. Look for (−51, 30), heading west, followed by 25 LLRR groups and a break at offset 102. No time is predicted.</p></details></section>
<section><div class=k>LLRRL · a different rule</div>
<h2>The first right turn is safe</h2>
<p>For a fixed cut, a left turn beyond it adds two units of credit and a right turn consumes three. Lean proves at least four are available at the first such right turn. The remaining problem concerns later turns.</p>
<p>In a separate 4,294,967,296-move check, <b>20 of 27</b> cuts had a smaller reserve later. The lowest observed reserve was <b>16</b>. Through the first trillion moves an earlier test found no negative balance among active cuts.</p>
<details><summary>Explore all 27 cuts</summary><p>Green shows the lowest reserve before an affected right turn. Orange extends it to the first-turn reserve. Lag counts moves until the first minimum in the sample.</p><div class=chart><table class=g><tr><th>Cut</th><th>Reserve</th><th>First</th><th>Min.</th><th>Lag</th></tr>GATES</table></div></details>
<p>Individual rings can run short as early as move 23. Credit elsewhere makes up the difference. With freely chosen entrances, a 108-move example breaks even a one-column allowance. The real entrance sequence matters.</p>
<p><b>Open question.</b> Can we show that enough cuts stay within a fixed allowance per crossing at every record? Lean now shows this condition is equivalent to logarithmic growth. No unconditional growth proof for LLRRL is claimed.</p></section>
<footer>Prepared with OpenAI Codex. Builds on Josh Miller’s proof and Tim McNamara’s shifted-start analysis. <a href="https://github.com/lcww1/turmite-lean/tree/41c63d555c02fd9a36d413032c216eb57f8af5b6/studies/five-phases">Published five-phase study</a>.</footer></html>"""
(root/'VIEW.html').write_text(doc.replace('STRIPS',rows).replace('GATES',gates))
