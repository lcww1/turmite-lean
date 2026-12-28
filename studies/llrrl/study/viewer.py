"""Generate the self-contained board viewer from a verified results directory."""
import csv,json,sys
from pathlib import Path
base=Path(__file__).resolve().parents[1]
def rows(p):
    with (base/'results'/p).open(newline="") as f:
        return list(csv.DictReader(f))
a=rows('site-records.csv')
b=rows('boards.csv')
data=[]
for r in range(1,33):
    p=[v for v in a if int(v['R'])==r]
    grid=[v['colours'] for v in b if int(v['R'])==r]
    assert len(grid)==2*r+1
    data.append(dict(t=int(p[0]['T']),x=int(p[0]['x']),y=int(p[0]['y']),grid=grid,
                     z=[int(row['Z']) for row in p]))
doc="""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>LLRRL · First arrivals</title>
<style>
*{box-sizing:border-box}body{margin:0;color:#183438;background:#f4f4ee;font:16px/1.45 system-ui;font-variant-numeric:tabular-nums}
main{max-width:1050px;margin:auto;padding:30px 26px} h1,h2,p{margin:0 0 12px}
h1{font:500 clamp(32px,5vw,52px)/1.13 Georgia,serif;letter-spacing:-1px} h2{font-size:19px}
header{font-size:12px;text-transform:uppercase;letter-spacing:2px;font-weight:700;color:#17695e;margin-bottom:12px}
section{display:grid;grid-template-columns:1.05fr 1fr;gap:24px;background:white;border:1px solid #d4ddd7;padding:22px;margin:20px 0}
canvas{width:100%;display:block;aspect-ratio:1;background:#faf9f2}
small,footer{font-size:13px;color:#475f5e}label{display:flex;font-weight:600;justify-content:space-between;margin-top:12px}
input{width:100%;accent-color:#0b675a;cursor:pointer;margin:9px 0 14px}
b,output{color:#00685a} #sum{font:500 40px/1.3 Georgia,serif;display:block}
table{border-collapse:collapse;text-align:right;width:100%;font-size:14px}
td,th{padding:5px 2px;border-bottom:1px solid #e5ece8}td:first-child,th:first-child{text-align:left}
i{display:inline-block;width:12px;height:12px;border:1px solid #8a939a;margin-right:6px;vertical-align:middle}
aside{background:#e8f4ec;padding:12px 16px;margin-top:14px}article{display:grid;grid-template-columns:1fr 1fr;gap:30px}
footer{border-top:1px solid #d4ddd7;padding-top:12px;margin-top:15px}a{color:#07584c}
@media(max-width:710px){section,article{grid-template-columns:1fr;gap:12px}main{padding:18px 14px}section{padding:14px}body{font-size:15px}}
</style><main>
<header>Liam Welsh &nbsp;·&nbsp; Turmite research &nbsp; / &nbsp; 28 Dec 2026</header>
<h1>LLRRL at the edge of its range</h1>
<p>All 272 tested cuts passed at the first 32 distance records. Lean proves why a bound at every record would give logarithmic growth. The step from these 32 boards to every future record is open.</p>
<section><div>
<h2 id="pose"></h2><p id="time"></p>
<canvas width="910" height="910" id="grid" role="img" aria-label="First-arrival board"></canvas>
<small>North is up. The red circle marks the landing before its next read. The faded square is excluded from the sum.</small>
</div><div>
<label for="r">First arrival at radius <output id="rv"></output></label>
<input id="r" type="range" min="1" max="32" value="32">
<label for="d">Cut d <output id="dv"></output></label>
<input id="d" type="range" min="0" max="15" value="15">
<table><thead><tr><th>Colour</th><th>Count</th><th>Weight</th><th>Product</th></tr></thead><tbody id="cells"></tbody></table>
<aside aria-live="polite">Exterior score S <b id="sum"></b><span id="test"></span></aside>
<p style="margin:12px 0 0" id="detail"></p>
</div></section>
<article><div><h2>Why these colours matter</h2>
<p>The sum outside cut d equals five times the number of crossing turns minus twice the number of reads in that exterior. This identity holds at every step. It lets us check the score from a single board.</p>
<p>Each pixel is one site. Colour 0 also represents an untouched site. Zero counts include the one extra south and west border in the proof square. Those border cells contribute nothing.</p></div>
<div><h2>What would settle the question</h2>
<p>At first arrival at radius R, test every integer cut with 0 ≤ 2d &lt; R. If 99 S ≤ R + b for one fixed nonnegative b across all records, the logarithmic upper bound follows. The viewer tests the stronger choice b = 0.</p>
<p>The innermost ring alone has a positive score at records 12, 14, 19 and 32. All their full exterior scores stay negative. Try those records with d = 0.</p></div></article>
<footer>Based on Josh Miller’s phase weights, Tim McNamara’s shifted-rule work and Liam Welsh’s Lean walker. Prepared with OpenAI Codex. <a href="README.md">Research note</a> · <a href="study/Board.lean">Lean proof</a> · <a href="results/boards.csv">Board data</a></footer>
</main><script>
const data=__BOARDS__, el=id=>document.getElementById(id), w=[0,-2,-4,-1,2],
colors=['#f4f3ed','#4aa2b4','#194c66','#7861a6','#eba337'],fmt=x=>x.toLocaleString('en-GB');
function render(){
 const R=+el('r').value, a=data[R-1], m=Math.floor((R-1)/2);
 el('d').max=m;el('d').disabled=m===0;
 const d=Math.min(m,+el('d').value),c=el('grid'),ctx=c.getContext('2d'),n=2*R+1,s=c.width/n;
 const counts=[0,0,0,0,0];
 el('rv').value=R+' / 32';el('dv').value=d+' / '+m;
 el('pose').textContent='Radius '+R+'  ·  ('+a.x+', '+a.y+')';
 el('time').textContent='Move '+fmt(a.t);
 ctx.clearRect(0,0,c.width,c.height);
 for(let y=R;y>=-R-1;y--)for(let x=-R-1;x<=R;x++){
   const k=x< -R||y< -R?0:Number(a.grid[R-y][x+R]);
   const hit=Math.max(Math.abs(x),Math.abs(x+1),Math.abs(y),Math.abs(y+1))>d;
   if(hit)counts[k]++;
   if(x< -R||y< -R)continue;
   ctx.fillStyle=colors[k];ctx.globalAlpha=hit?1:.13;
   ctx.fillRect((x+R)*s,(R-y)*s,s-.8,s-.8)
 }
 ctx.globalAlpha=1;
 if(d){ctx.strokeStyle='#395449';ctx.lineWidth=1.7;ctx.setLineDash([6,5]);ctx.strokeRect((R-d)*s,(R-d+1)*s,2*d*s,2*d*s);ctx.setLineDash([])}
 ctx.strokeStyle='#bf2833';ctx.lineWidth=4;ctx.beginPath();ctx.arc((R+a.x+.5)*s,(R-a.y+.5)*s,Math.max(5,s*.35),0,2*Math.PI);ctx.stroke();
 el('cells').innerHTML=counts.map((v,k)=>'<tr><td><i style="background:'+colors[k]+'"></i>'+k+'</td><td>'+fmt(v)+'</td><td>'+w[k]+'</td><td>'+fmt(v*w[k])+'</td></tr>').join('');
 let S=counts.reduce((v,u,i)=>v+u*w[i],0);
 if(S!==a.z.slice(d).reduce((x,y)=>x+y,0))throw Error('Board mismatch');
 el('sum').textContent=fmt(S);
 el('test').textContent='99 × S = '+fmt(99*S)+(99*S<=R?' ≤ ':' > ')+R+(99*S<=R?'   ·   Pass':'   ·   Fail');
 el('detail').textContent='Ring 1 alone scores '+(a.z[0]>0?'+':'')+a.z[0]+'. '+(d?'Cut '+d+' excludes it.':'Cut 0 includes every ring.');
 c.setAttribute('aria-label','Radius '+R+' at move '+a.t+', cut '+d+', score '+S);
}
el('r').oninput=el('d').oninput=render;render();
</script></html>"""
(base/'REPORT.html').write_text(doc.replace('__BOARDS__',json.dumps(data,separators=(',',':'))))
