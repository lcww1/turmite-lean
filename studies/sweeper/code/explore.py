"""Build the standalone sweeper memory explorer using only packaged CSVs."""
from pathlib import Path
from join import d
import csv,gzip,json
series={'early':[]}
with open(d/'onset.csv') as f:
    for r in csv.DictReader(f):
        if int(r['t'])<=1865:
            series['early'].append([int(r[k]) for k in ['t','live','radius','gap','ideal_live','ideal_radius','ideal_gap']])
with gzip.open(d/'cut-profiles.csv.gz','rt') as f:
    for r in csv.DictReader(f):
        if 107<=int(r['n'])<=109:
            series.setdefault(r['n'],[]).append([int(r[k]) for k in ('t','L','R','G')])
html="""<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Memory along a sweep</title>
<style>
*{box-sizing:border-box}body{background:#f6f5ee;color:#122e39;font:16px/1.45 system-ui;margin:0}main{max-width:1030px;margin:auto;padding:32px 4%}
h1{font:500 clamp(32px,5vw,50px) Georgia,serif;letter-spacing:-.03em;margin:8px 0 12px}
p{max-width:78ch;margin:10px 0 18px}small{font:700 12px system-ui;letter-spacing:.12em;color:#39665d}
.row,nav{display:flex;align-items:center;gap:10px 20px;flex-wrap:wrap}
nav{margin:22px 0 12px;gap:6px}button,select{border:1px solid #c5cdc7;background:#fffdf7;font:inherit;color:inherit;padding:7px 12px;border-radius:7px;cursor:pointer}
button[aria-pressed=true]{color:white;background:#123e46;border-color:#123e46}
article{background:#fffef9;padding:18px 20px;border:1px solid #d5dbd5;border-radius:14px}
#charts{display:grid;gap:5px}svg{width:100%;display:block;overflow:visible;touch-action:pan-y;cursor:crosshair}
label,b{font-weight:650}strong,output,.val{font-variant-numeric:tabular-nums}
.name{font-size:15px;font-weight:650}.val{margin-left:9px;color:#076859;font-weight:650}.orange{color:#ba4619}
#meta{padding:9px 0;display:flex;gap:6px 24px;flex-wrap:wrap;font-size:14px}
input{width:100%;accent-color:#066b60}footer{font-size:14px;color:#456068;margin-top:14px}
@media(max-width:620px){article{padding:12px}main{padding-top:18px}.name,button,.val{font-size:14px}.row{gap:8px}nav{margin-top:12px}}
</style>
<main><small>LRLRRR &nbsp; / &nbsp; MEMORY AT EACH CUT</small>
<h1>What the ant must read again</h1>
<p>Each live cell holds a nonzero write that the ant will read again. The radius measures the farthest such cell from the head. The gap measures the entire interval from writing a cell to reading it again.</p>
<nav aria-label="Choose a comparison"><button data-key="early">First differences</button><button data-key="107">Cycle 107</button><button data-key="108">Cycle 108</button><button data-key="109">Cycle 109</button></nav>
<article><div class="row"><label for="cut">Cut within selection</label><output id="loc"></output><button id="special">Show last difference</button></div>
<input type="range" id="cut" min="0" step="1"><div id="meta"></div>
<div id="charts"></div></article>
<p id="note"></p>
<footer>Read clocks are zero-based. A cut follows the stated number of moves. The dashed orange line shows the prepared seed. Where it meets the solid green line, both walks have the same value. All values come from exact integer traces.</footer>
</main>
<script>
const series=DATA,el=id=>document.getElementById(id),fmt=n=>n.toLocaleString('en-US'),cut=el('cut')
let choice,rows,pins=[],W=840,H=104,left=54,right=16,Ys=[]
const keyCuts={early:1863,107:2691,108:2715,109:3498}
function go(index){
 cut.value=Math.max(0,Math.min(index,rows.length-1))
 const j=+cut.value,d=rows[j]
 el('loc').textContent=fmt(j)+' / '+fmt(rows.length-1)
 el('meta').innerHTML='<span>Blank clock <b>'+fmt(12676236633+d[0])+'</b></span><span>Prepared clock <b>'+fmt(d[0])+'</b></span>'
 for(let k=1;k<=3;k++){
 el('v'+k).textContent='Blank '+fmt(d[k])
 el('p'+k).textContent='Prepared '+fmt(d[k+3]??d[k])
 el('line'+k).setAttribute('transform','translate('+xx(j)+',0)')
 el('pin'+k).setAttribute('cy',Ys[k](d[k]))
 }}
const xx=j=>left+(W-left-right)*j/(rows.length-1)
function selectSection(key){
 choice=key;rows=series[key];cut.max=rows.length-1
 document.querySelectorAll('nav button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.key===key))
 el('special').textContent=key==='early'?'Last difference':key==='109'?'Lowest gap':'Peak live count'
 el('note').textContent=({early:'At cut 1,863 the last planted colour still matters. Advance one move to see the live counts and longest gaps meet. The radii already agree from cut 624.',107:'This is the complete half-plane entrance. The count nearly doubles, while the longest gap remains 10,556 moves.',108:'In phase 0 the number of live cells peaks near the bottom. The longest gap stays constant as the ant returns.',109:'In phase 1 the longest gap drops for 167 cuts, offsets 3,395 through 3,561 inclusive. Drag across the shaded interval to follow the three shorter links.'})[key]
 W=Math.min(940,Math.max(315,Math.round(el('charts').clientWidth)))
 el('charts').innerHTML=''
 for(let k=1;k<=3;k++){
 const values=rows.flatMap(r=>[r[k],r[k+3]??r[k]]),low=Math.min(...values),high=Math.max(...values)
 const y=v=>high===low?H/2:8+(high-v)*(H-16)/(high-low)
 Ys[k]=y
 const path=i=>rows.map((r,j)=>xx(j).toFixed(2)+','+y(r[i]??r[k]).toFixed(2)).join(' ')
 const guide=(v)=>'<line x1="'+left+'" x2="'+(W-right)+'" y1="'+y(v)+'" y2="'+y(v)+'" stroke="#d8dfd8"/><text fill="#4e6467" text-anchor="end" font-size="12" x="'+(left-7)+'" y="'+(y(v)+4)+'">'+fmt(v)+'</text>'
 const block=document.createElement('div')
 block.innerHTML='<div><span class="name">'+['','Live cells','Radius','Longest gap'][k]+'</span><span class="val" id="v'+k+'"></span> <span class="val orange" id="p'+k+'"></span></div><svg viewBox="0 0 '+W+' '+H+'">'+
 (choice==='109'?'<rect x="'+xx(3395)+'" width="'+(xx(3562)-xx(3395))+'" height="'+H+'" fill="#fbe4c6"/>':'')+
 guide(high)+(low===high?'':guide(low))+
 '<polyline fill="none" stroke="#067263" stroke-width="2.5" points="'+path(k)+'"/><polyline fill="none" stroke="#c95520" stroke-width="1.2" stroke-dasharray="5 5" points="'+path(k+3)+'"/><g id="line'+k+'"><path stroke="#162e38" opacity=".55" d="M0,0v'+H+'"/><circle id="pin'+k+'" r="4.5" fill="#123e46" stroke="white"/></g></svg>'
 el('charts').appendChild(block)
 const chart=block.querySelector('svg')
 function hit(e){let r=chart.getBoundingClientRect();go(Math.round(((e.clientX-r.left)*W/r.width-left)/(W-right-left)*(rows.length-1)))}
 chart.onpointerdown=e=>{chart.setPointerCapture(e.pointerId);hit(e)}
 chart.onpointermove=e=>{if(e.buttons)hit(e)}
 }
 go(keyCuts[choice])
}
document.querySelectorAll('nav button').forEach(b=>b.onclick=()=>selectSection(b.dataset.key))
cut.oninput=()=>go(+cut.value);el('special').onclick=()=>go(keyCuts[choice])
selectSection('109')
window.onresize=()=>{const i=cut.value;selectSection(choice);go(i)}
</script></html>"""
Path('sweeper/memory.html').write_text(html.replace('=DATA,','='+json.dumps(series,separators=(',',':'))+','))
