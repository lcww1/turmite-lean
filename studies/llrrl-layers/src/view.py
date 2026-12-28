"""Offline viewer of the unit-slot certificates."""
import csv,json
from pathlib import Path
from collections import defaultdict
base=Path(__file__).resolve().parents[1]
b=defaultdict(lambda:dict(grid=[],pay=defaultdict(list)))
for a in csv.DictReader((base/'expansion/boards.csv').open()):
    b[a['R']]['grid'].append(a['colours'])
for a in csv.DictReader((base/'expansion/site-records.csv').open()):
    b[a['R']]['t']=int(a['T'])
for a in csv.DictReader((base/'matching/payments.csv').open()):
    b[a['R']]['pay'][a['x']+','+a['y']].append([int(a['sourceX']),int(a['sourceY']),int(a['slot'])])
html="""<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>LLRRL | Matching the colours</title>
<style>
*{box-sizing:border-box}body{font:16px/1.55 system-ui;margin:auto;max-width:1100px;background:#f5f4ed;color:#173538;padding:3vw;font-variant-numeric:tabular-nums}h1{font:500 clamp(31px,5vw,49px)/1.06 Georgia;margin:.24em 0}h2{font-size:19px;margin:6px 0}
header{font-size:13px;color:#1b6958;letter-spacing:2px;font-weight:700;text-transform:uppercase}
main{background:white;display:grid;grid-template-columns:1.25fr 1fr;gap:24px;padding:20px;border:1px solid #d0d9d6}
canvas{width:100%;aspect-ratio:1;cursor:crosshair}label{display:flex;justify-content:space-between;align-items:center;gap:12px}
input{width:100%;accent-color:#167765}button,select{font:inherit;background:#e4f0ea;padding:6px;border:1px solid #aabdb7;border-radius:6px;color:inherit;cursor:pointer}
button{margin:3px 4px 3px 0}p{margin:9px 0 16px}b,output{color:#006555}aside{padding:13px;background:#ecf4f1;margin:14px 0}small{color:#465e63}a{color:#075849}ul{padding-left:18px}
@media(max-width:715px){main{grid-template-columns:1fr;gap:8px;padding:14px}}
</style><header>Liam Welsh · Turmite research · LLRRL</header>
<h1>Where do the two units go?</h1>
<p>Every gold site contributes +2. Select one to see which sites absorb those two units. Each negative unit is used at most once. The displayed assignment works for all the required cuts on that board.</p>
<main><div><canvas id="grid" width="950" height="950" aria-label="Record board with the selected gold site and source sites circled"></canvas>
<small>North is up. The dotted square bounds the excluded part of the innermost region at the largest tested cut. The red circle marks the selected gold site. The other circles mark its sources.</small></div>
<div><label for="r">Record radius <output id="radius"></output></label><input type="range" id="r" min="1" value="17">
<div id="time"></div><p><button id="ex17">Record 17</button><button id="ex19">Record 19</button><button id="latest">Record 34</button></p>
<label for="site">Gold site <select id="site"></select></label><aside id="detail" aria-live="polite"></aside>
<h2>Why the square matters</h2>
<p>A source must be at least as far out as the gold site, up to the first ring outside the dotted square. Beyond it, either site may be farther out. Both belong to every exterior we test.</p>
<p>Records 17 and 19 need this flexibility to stay within two hops. At record 34, (1, 3) needs a third hop. Its 14 eligible neighbours within two hops are blank or gold. One hop connects sites sharing an accessible face.</p>
<small>Teal gives 2 units, dark blue 4 and purple 1. A slot is one of these units, numbered from zero. The lines join endpoints and do not trace the ant.</small></div></main>
<p><b>Scope</b> · These are finite witnesses. A proof that suitable assignments exist at every future record is open. <a href="README.md">Research note</a> · <a href="matching/payments.csv">Unit assignments</a></p>
<script>
const B=__DATA__, $=x=>document.getElementById(x), max=Object.keys(B).length;
const rad=(x,y)=>Math.max(Math.abs(x),Math.abs(y),Math.abs(x+1),Math.abs(y+1));
$('r').max=max;
function change(r,target){
 $('r').value=r;$('radius').textContent=r+' / '+max;
 let b=B[r],sites=Object.keys(b.pay);
 $('time').textContent='Move '+b.t.toLocaleString('en-GB')+' · '+sites.length+' gold sites';
 $('site').innerHTML=sites.map(s=>'<option>'+s+'</option>').join('');
 if(sites.includes(target))$('site').value=target;
 $('site').disabled=!sites.length;draw();
}
function draw(){
 const r=+$('r').value,b=B[r],c=$('grid'),g=c.getContext('2d'),s=c.width/(2*r+1),q=Math.ceil(r/2);
 const colours=['#f1f2ee','#2da594','#225484','#9278b5','#ecad37'];
 g.clearRect(0,0,c.width,c.height);
 b.grid.forEach((line,i)=>[...line].forEach((k,j)=>{g.fillStyle=colours[k];g.fillRect(s*j,s*i,s-1,s-1)}));
 g.strokeStyle='#172f33';g.lineWidth=2;g.setLineDash([6,5]);g.strokeRect((r-q+1)*s,(r-q+2)*s,2*(q-1)*s,2*(q-1)*s);g.setLineDash([]);
 const key=$('site').value;
 if(!key){$('detail').textContent='No gold sites at this record.';return}
 const [x,y]=key.split(',').map(Number),xx=v=>s*(v+r+.5),yy=v=>s*(r-v+.5);
 function circle(a,h,color){g.beginPath();g.strokeStyle=color;g.lineWidth=4;g.arc(xx(a),yy(h),.6*s,0,Math.PI*2);g.stroke()}
 let items='';
 for(const [u,v,k] of b.pay[key]){
  g.beginPath();g.moveTo(xx(x),yy(y));g.lineTo(xx(u),yy(v));g.lineWidth=3;g.strokeStyle='#162831';g.stroke();
  circle(u,v,'#10222a');items+='<li>('+u+', '+v+'), ring '+rad(u,v)+', slot '+k+'</li>';
 }
 circle(x,y,'#c12d27');
 $('detail').innerHTML='<b>Ring '+rad(x,y)+' · source ring ≥ '+Math.min(q,rad(x,y))+'</b><ul>'+items+'</ul>Both units covered.';
}
$('site').onchange=draw;$('r').oninput=()=>change(+$('r').value);
$('grid').onclick=e=>{let a=e.target.getBoundingClientRect(),r=+$('r').value,n=2*r+1,x=Math.floor(n*(e.clientX-a.left)/a.width)-r,y=r-Math.floor(n*(e.clientY-a.top)/a.height),k=x+','+y;if(k in B[r].pay){$('site').value=k;draw()}};
$('latest').onclick=()=>change(max,'1,3');$('ex17').onclick=()=>change(17,'-4,10');$('ex19').onclick=()=>change(19,'-4,-15');$('latest').click();
</script></html>"""
(base/'VIEW.html').write_text(html.replace('__DATA__',json.dumps(b,separators=(',',':'))))
