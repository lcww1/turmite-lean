from pathlib import Path
from markdown_it import MarkdownIt
import html,re,math,csv,xml.etree.ElementTree as ET
from decimal import Decimal
md=MarkdownIt('commonmark',{'html':True}).enable('table')
P=Path
bars=[(w,h,10**6*(Decimal(hi)-Decimal(lo))) for p,w,h,lo,hi in list(csv.reader(open('calculation/Intervals.csv')))[1:] if p=='2/3']
def pos(v):
    return 128+math.log10(float(v)/10)*136
svg=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 800 350" role="img" aria-labelledby="ttl"><title id="ttl">Gap between bounds per million moves, two-thirds right</title><rect width="800" height="350" fill="#eff4f0" rx="10"/><g font-family="sans-serif" fill="#173b41" font-size="18">','<text x="26" y="35" font-size="20" font-weight="bold">Gap per million moves at two-thirds</text>']
for e in range(1,6):
    x=pos(10**e)
    svg.append(f'<path stroke="#c2d4d0" d="M{x} 55v235"/><text x="{x}" y="321" text-anchor="middle">{10**e:,}</text>')
for i,(w,h,g) in enumerate(bars):
    x=pos(g);y=79+i*47
    svg.append(f'<text x="24" y="{y+6}">{w} × {h}</text><line x1="128" x2="{x}" y1="{y}" y2="{y}" stroke="#408279" stroke-width="5"/><circle r="7" cx="{x}" cy="{y}" fill="#ad522a"/><text x="{x+15}" y="{y+6}" font-weight="bold">{g:,.2f}</text>')
svg=''.join(svg)+'</g></svg>'
ET.fromstring(svg)
P('bounds.svg').write_text(svg+'\n')
body=md.render(P('PAPER.md').read_text())
assert '*' not in body
body=re.sub('<img [^>]+>',svg,body)
body=re.sub('<h2>([1-9])[.]',r'<h2 id="s\1">\1.',body)
nav=''.join(f'<a href="#s{i}">{s}</a>' for i,s in enumerate(['Result','Records','Letters','Boundary','Rates','Long laps','Balance','Open','Checks'],1))
refs={}
def link(m):
    path=m[1]
    if path.startswith('https:'):return m[0]
    assert P(path).is_file(),path
    i=refs.setdefault(path,'file'+str(len(refs)))
    return f'href="#{i}"'
def mobtable(t):
    heads=re.findall(r'<th>(.*?)</th>',t[0])
    num=iter(heads*len(re.findall(r'<tr>',t[0])))
    return re.sub('<td>',lambda m:'<td data-label="'+html.escape(next(num))+'">',t[0])
body=re.sub('<table>.*?</table>',mobtable,body,flags=re.S)
body=re.sub(r'href="([^"]+)"',link,body)
notes=md.render(P('Verification.md').read_text())
notes=re.sub(r'href="([^"]+)"',link,notes)
for f in list(sorted(P('ReturnLaw').glob('*.lean')))+[P('calculation/Bounds.py'),P('calculation/README.md'),P('verification/nanoda.log')]:
    refs.setdefault(str(f),'file'+str(len(refs)))
files=''
for p,i in refs.items():
    src=notes if p=='Verification.md' else '<pre>'+html.escape(P(p).read_text())+'</pre>'
    files+=f'<details id="{i}"><summary>{html.escape(p)}</summary>{src}</details>'
css="""
*{box-sizing:border-box}html{scroll-padding-top:4.3rem}body{margin:0;color:#1b343a;background:#fcfbf7;font:19px/1.61 Georgia,serif}nav{position:sticky;top:0;background:#103b44;z-index:5}nav div{display:flex;justify-content:space-between;overflow:auto;gap:1.3rem;margin:auto;max-width:900px;padding:1rem}nav a{font:600 14px/1.3 system-ui;text-decoration:none;color:white;white-space:nowrap}
main{max-width:850px;margin:auto;padding:4.2rem 1.2rem 6rem}h1,h2,h3{letter-spacing:-.025em;line-height:1.12;color:#133f48;text-wrap:balance}h1{font-size:clamp(2.25rem,6.1vw,3.6rem);margin:0}h1+p{font:15px/1.5 system-ui;color:#95502e;margin:1.4rem 0 2rem}h1+p+p{font-size:1.23em}h2{border-top:2px solid #b1ccc4;padding-top:1.2em;margin-top:2em;font-size:1.77em}a{color:#076861;text-underline-offset:3px}a:hover{color:#c07131}table{width:100%;border-collapse:collapse;font:15px/1.48 system-ui;margin:1.8rem 0;font-variant-numeric:tabular-nums}
td,th{text-align:left;vertical-align:top;padding:.85em;border-bottom:1px solid #c4d2cf}th{background:#194b50;color:white}td:first-child{font-weight:600}tr:nth-child(even){background:#ebf2ee}sup,sub{line-height:0}svg{width:100%;display:block}p:has(svg)+p{font:15px/1.45 system-ui;color:#45615c}blockquote{border-left:4px solid #24766c;background:#ebf3ef;margin:1.4em 0;padding:.7em 1em}blockquote p{margin:0}li{margin:.65rem 0}pre{overflow:auto;font:13px/1.48 monospace;background:#fff;padding:1rem;border:1px solid #cedfd7;max-height:65vh}summary{font:600 15px/1.4 system-ui;padding:.74rem;color:#125d5b;cursor:pointer}details{border-top:1px solid #bdd2ce}code{font-size:.86em}p,td,summary,li{overflow-wrap:anywhere}
@media(max-width:680px){body{font-size:17px}main{padding:2em 1em}table,tbody,tr,td{display:block}thead{display:none}td{padding:.5em;border:0}td:before{display:block;content:attr(data-label);font-size:.82em;font-weight:600;color:#4a6a67}td:first-child{background:#dcebe5}h2{font-size:1.58em}tr{margin:.8rem 0}}
@media print{nav,#supp,details{display:none}body{font-size:10.7pt;background:white;color:black}main{padding:0;max-width:none}h1{font-size:29pt}table{font-size:9pt}tr,blockquote,svg{break-inside:avoid}h2{break-after:avoid}th{background:white;color:black}a{color:inherit;text-decoration:none}svg{max-height:230px}}
"""
js="""function reveal(){const el=document.getElementById(location.hash.slice(1));if(el?.tagName==='DETAILS'){el.open=true;el.scrollIntoView()}}addEventListener('hashchange',reveal);reveal()"""
out=f'<!doctype html><html lang="en-GB"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>How often does a biased mirror ant come home? · TurmiteLean</title><style>{css}</style><body><nav><div>{nav}</div></nav><main>{body}<h2 id="supp">Supporting material</h2>{files}</main><script>{js}</script></body></html>'
for ref in re.findall(r'href="#([^"]+)"',out):assert 'id="'+ref+'"' in out,ref
P('PAPER.html').write_text(out)
print(len(refs),'local documents embedded.',len(out),'characters')
