"""Rebuild the standalone record explorer from the archived tables."""
import csv,json,sys
from pathlib import Path
d=Path(sys.argv[1])
def data(p):
    with p.open() as f:return [{k:int(v) if k!='colours' and v.lstrip('-').isdigit() else v for k,v in row.items()} for row in csv.DictReader(f)]
def panel(word):
    f=d/word
    P={n:data(f/(n+'.csv')) for n in ('records','layers','terminal','excursions','grid')}
    if word=='lrrll':P.update(witness=data(f/'witness.csv'))
    else:P.update(matching=data(d/'matching/matching.csv'))
    return P
bundle={w.upper():panel(w) for w in ('llrrl','lrrll')}
(d/'VIEW.html').write_text("""<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>When is a layer ready? | Liam Welsh</title>
<style>
:root{--bg:#f7f5ef;--fg:#142e39;--muted:#52656a;--line:#c8cec7;--ok:#006c60;--no:#a83b11}*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--fg);font:16px/1.48 system-ui,sans-serif;font-variant-numeric:tabular-nums}main{max-width:1140px;margin:auto;padding:26px clamp(14px,4vw,48px)}header{border-top:4px solid;padding-top:12px;display:flex;flex-wrap:wrap;justify-content:space-between;gap:8px}
header,b.label{font-weight:650;letter-spacing:.12em;font-size:11px;text-transform:uppercase}h1{font-family:Georgia,serif;font-weight:400;font-size:clamp(35px,5vw,61px);line-height:1.1;margin:22px 0 10px;letter-spacing:-.03em}h2{font:normal 26px Georgia,serif;margin:0 0 12px}p{margin:6px 0 12px;max-width:820px}small,.fine{color:var(--muted);font-size:13px}.controls,.links{display:flex;align-items:center;gap:8px;flex-wrap:wrap}button,select{background:transparent;color:inherit;border:1px solid #b5beb9;border-radius:5px;padding:8px 12px;font:600 14px system-ui;cursor:pointer}button[aria-pressed=true]{background:var(--fg);color:white}button:disabled{opacity:.45;cursor:default}button:focus-visible,select:focus-visible,input:focus-visible{outline:3px solid #c56310}input{accent-color:var(--ok);min-width:110px;flex:1}output{font-weight:700;min-width:84px;text-align:center}
.controls{margin:20px 0 12px;padding:12px 0;border-block:1px solid var(--line)}.links button{border:none;text-decoration:underline;text-underline-offset:4px;padding:3px 7px;color:var(--ok);font-weight:500}
.metrics{display:grid;grid-template-columns:1.2fr 1fr 1fr 1fr;gap:16px;margin:24px 0 18px}strong{display:block;font-weight:550;font-size:clamp(20px,2.5vw,30px);line-height:1.4}.cols{display:grid;grid-template-columns:minmax(0,1.45fr) minmax(0,1fr);gap:26px;margin-top:18px}section{border-top:1px solid var(--line);padding-top:18px}
.ok{color:var(--ok)}.no{color:var(--no)}#story{background:white;padding:13px 18px;border-left:4px solid currentColor}svg{display:block;width:100%;height:auto}canvas{display:block;width:min(100%,315px);margin:auto;image-rendering:pixelated}#pose{text-align:center}.legend{display:flex;gap:14px;justify-content:center;margin:8px 0}i{display:inline-block;width:12px;height:12px;margin-right:4px;vertical-align:-1px;border:1px solid #74887c}#details{padding-top:6px}footer{border-top:1px solid var(--line);margin-top:28px;padding:16px 0}table{width:100%;border-collapse:collapse;font-size:14px}td{border-bottom:1px solid var(--line);padding:6px 2px}td+td{text-align:right;font-weight:560}a{color:var(--ok)}
@media(max-width:780px){.cols{grid-template-columns:1fr}.metrics{grid-template-columns:1fr 1fr}.controls input{order:10;flex-basis:100%}#prev,#next{padding:8px}.metrics small{font-size:12px}header{font-size:10px}}
</style><main><header><span>Turmite research &nbsp; / &nbsp; Liam Welsh</span><span>28 December 2026 &nbsp; · &nbsp; Record explorer</span></header>
<h1>When is a layer ready?</h1>
<p>At each first arrival at site radius <b>R</b>, check how often the walker has visited a particular face layer. A layer stays ready once its count clears the threshold. The open question is whether a ready layer always keeps pace with the expanding path.</p>
<div class="controls"><button id="LRRLL">LRRLL</button><button id="LLRRL">LLRRL</button><button id="prev" aria-label="Previous radius">−</button><output id="R"></output><button id="next" aria-label="Next radius">+</button><input type="range" id="scrub" aria-label="Site radius" min="1"><select id="ratio" aria-label="Layer fraction"><option value=".25">¼ radius</option><option value=".4">⅖ radius</option><option value=".5">½ radius</option></select></div>
<div class="links"><small>Jump to</small><button id="miss">Layer 8 misses</button><button id="recover">Layer 8 qualifies</button><button id="short">Two-hop shortage</button><button id="last">Latest record</button></div>
<div class="metrics" id="metrics"></div><div id="story" aria-live="polite"></div>
<div class="cols"><section><h2>How far out is the ready region?</h2><small>Pre-turn visits divided by the threshold · logarithmic scale</small>
<svg viewBox="0 0 540 254" id="plot" role="img" aria-label="Visit counts compared with threshold by layer"></svg>
<p class="fine"><b class="ok">Green</b> layers passed. <b class="no">Rust</b> layers have yet to qualify. The outlined column marks the selected layer. Values below 0.01× are shown at the bottom.</p>
<div id="details"></div></section>
<section><h2>The board at first arrival</h2><canvas id="board" role="img" aria-label="Walker board, north up"></canvas><div class="legend" id="key"></div><div id="pose" class="fine"></div></section></div>
<div class="cols"><section><h2>The excursion containing this record</h2><div id="exc"></div><p class="fine">Home means the face at the origin. The table uses one-based move numbers. The interval excludes both visits to home. Net weight loss is the initial weight minus the final weight over the sites read during that interval.</p></section><section><h2 id="asideTitle"></h2><div id="aside"></div></section></div>
<footer class="fine" id="foot"></footer></main>
<script>
const data=__DATA__, $=id=>document.getElementById(id),n=x=>x.toLocaleString('en-US'),palette=['#ebe8de','#137d79','#183552','#d79e40','#a63b29']
let word='LRRLL',r=45
const table=rows=>'<table>'+rows.map(([a,b])=>'<tr><td>'+a+'</td><td>'+b+'</td></tr>').join('')+'</table>'
const show=(w,R)=>{word=w;r=R||data[w].records.length;draw()}
const jump=(w,R)=>{$('ratio').value='.25';show(w,R)}
for(const w of Object.keys(data))$(w).onclick=()=>show(w)
$('next').onclick=()=>show(word,r+1);$('prev').onclick=()=>show(word,r-1)
$('miss').onclick=()=>jump('LRRLL',29);$('recover').onclick=()=>jump('LRRLL',30);$('short').onclick=()=>jump('LLRRL',34)
$('last').onclick=()=>show(word);$('scrub').oninput=e=>show(word,+e.target.value);$('ratio').onchange=()=>draw()
function draw(){
 const p=data[word],a=p.records[r-1],e=p.excursions[r-1],L=p.layers.filter(v=>v.R==r),q=Math.ceil(r*Number($('ratio').value)),u=L[q],ok=u.visits>u.threshold,last=p.terminal
 const first=last[q].firstHeavy,qty=p.records.length
 for(const w of Object.keys(data))$(w).setAttribute('aria-pressed',word===w)
 $('prev').disabled=r===1;$('next').disabled=r===qty;$('R').textContent='R = '+r
 $('scrub').max=qty;$('scrub').value=r
 $('metrics').innerHTML=[['First arrival',n(a.T)],['Selected layer',q],['Visits',n(u.visits)],['Must exceed',n(u.threshold)]].map(([k,v])=>'<div><small>'+k+'</small><strong>'+v+'</strong></div>').join('')
 $('story').className=ok?'ok':'no'
 $('story').textContent=ok?'Passed. Layer '+q+' qualified at move '+n(first)+', '+n(a.T-first)+' moves before this record.':'Missed by '+n(u.threshold+1-u.visits)+' visits. '+(first?'Layer '+q+' qualified '+n(first-a.T)+' moves later.':'The layer was still below the required count at the end of the main run.')
 const dx=474/r,base=184,ys=k=>base-21*k
 let g='<g font-family="system-ui" font-size="12" fill="#425960">'
 for(const t of [-2,0,2,4,6,8])g+='<path stroke="'+(t?'#d2d8d0':'#213c42')+'" d="M50 '+ys(t)+'h478"/><text x="44" text-anchor="end" y="'+(ys(t)+4)+'">'+(['0.01×','1×','100×','10⁴×','10⁶×','10⁸×'][t/2+1])+'</text>'
 for(const b of L.slice(1)){
  let x=53+(b.r-1)*dx,y=ys(Math.max(-2,Math.min(8,Math.log10(b.visits/b.threshold)))),pass=b.visits>b.threshold
  if(b.r===q)g+='<rect x="'+x+'" y="8" width="'+dx+'" height="221" fill="none" stroke="#122c39" stroke-width="1.6"/>'
  g+='<rect x="'+(x+.13*dx)+'" y="'+Math.min(base,y)+'" width="'+(.74*dx)+'" height="'+Math.max(1.5,Math.abs(y-base))+'" fill="'+(pass?'#00796d':'#bc542f')+'"><title>Layer '+b.r+' · '+n(b.visits)+' visits</title></rect>'
  if(b.r===q||((b.r%5===0||b.r===1)&&Math.abs(b.r-q)*dx>=20))g+='<text x="'+(x+dx/2)+'" y="248" text-anchor="middle">'+b.r+'</text>'
 }
 $('plot').innerHTML=g+'</g>'
 let gap=Math.max(u.firstVisit,u.widestGap,a.T-u.lastVisit+1)
 $('details').innerHTML=table([['Layer first visited',u.firstVisit?n(u.firstVisit):'Not yet'],['Longest completed absence',u.widestGap?n(u.widestGap-1):'—'],['Gap test alone',gap*(u.threshold+1)<=a.T?'Sufficient':'Inconclusive']])
 let c=$('board'),m=2*r+1;c.width=c.height=8*m;const ctx=c.getContext('2d')
 for(const line of p.grid.filter(v=>v.R===r))[...line.colours].forEach((v,j)=>{ctx.fillStyle=palette[+v];ctx.fillRect(j*8,(r-line.y)*8,8,8)})
 ctx.fillStyle='#131b21';ctx.fillRect((a.x+r)*8,(r-a.y)*8,8,8);ctx.fillStyle='white';ctx.fillRect((a.x+r)*8+2,(r-a.y)*8+2,4,4)
 $('key').innerHTML=palette.map((v,j)=>'<span><i style="background:'+v+'"></i>'+j+'</span>').join('')
 $('pose').textContent='□  Landing ('+a.x+', '+a.y+') · facing '+['north','east','south','west'][a.d]+' · north is up'
 $('exc').innerHTML=table([['Last home visit',n(e.leftHome)],['Next home visit',n(e.rightHome)],['Away from home',n(e.away)+' moves'],['Distinct sites',n(e.distinct)],['Net weight loss',n(e.netLoss)]])
 if(p.matching){
  $('asideTitle').textContent='Unpaid colour units'
  let stats=p.matching.filter(m=>m.R===r)
  $('aside').innerHTML=table([['cut',2,'Two hops'],['cut',3,'Three hops'],['slack',2,'Two hops, one ring inward']].map(([k,h,l])=>[l,n(stats.find(v=>v.mode==k&&v.hops==h).unpaid)]))+'<p class="fine">These are exact minima using the capped direction rule. Zero means every unit received a distinct source.</p>'
 }else{
  $('asideTitle').textContent='Inside or outside?'
  let w=p.witness.filter(v=>v.r===q)
  $('aside').innerHTML=w.length?table(w.map(v=>['Longest '+v.side+' gap',n(v.n)]))+'<p class="fine">Completed absences from layer '+q+' over the whole 2³⁸-move run, including visits after the selected record.</p>':'<p class="fine">Separate inward and outward timings were collected through layer 15.</p>'
 }
 const reach=last.find(v=>v.r>0&&!v.firstHeavy).r-1
 $('foot').textContent=word+' · Main run through '+n(last[0].T)+' moves. All layers from 1 through '+reach+' are ready, covering the quarter test through radius '+4*reach+' if reached. The separate forecast extension is excluded. Counts are finite evidence. See the research note for the Lean hypotheses and credit.'
}
draw()
</script></html>""".replace('__DATA__',json.dumps(bundle,separators=(',',':'))))
