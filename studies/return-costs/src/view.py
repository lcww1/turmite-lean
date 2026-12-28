from pathlib import Path
import csv,json,sys
from decimal import Decimal as D,getcontext
from accounts import data
getcontext().prec=45
here=Path(__file__).resolve().parents[1]
e=here/'evidence'
def view(actual,blocks,west):
 v=(here/'src/reader.html.in').read_text()
 forecasts=[]
 for name,t,c in [('LRRLL',1500000000000,960290),('LLRRL',10**12,640166),('Other four pooled',2**40,704953)]:
    pred=D(1803551*t)/c;err=actual-pred
    if name=='LRRLL':
        primary='The LRRLL forecast was within '+f'{abs(err*100/pred):.5f}%'+', with qualification '+f'{abs(err):,.0f} moves '+('later' if err>0 else 'earlier')+' than predicted'
    forecasts.append(f'<tr><td>{name}</td><td>{pred:,.0f}</td><td>{err:+,.0f}</td><td>{err*100/pred:+.5f}%</td></tr>')
 bars=['<text x="58" y="18">Peak flagged faces per 100 crossings</text>']
 for n in (0,4,8,12):
    y=181-12*n
    bars.append(f'<path d="M54 {y}H831" stroke="#dae1de"/><text x="44" y="{y+4}" text-anchor="end">{n}%</text>')
 for d,c,s,y,t in data(e/'finite.csv'):
    a=s/max(y,1)*1200;x=58+d*21;fill='#985319' if d==0 else '#076857'
    bars.append(f'<rect class="bar" x="{x}" y="{181-a:.3f}" width="13" height="{max(1,a):.3f}" rx="2" fill="{fill}"><title>Cut {d} · {s} faces · {y} crossings · move {t:,}</title></rect>')
    if d%3==0:bars.append(f'<text x="{x+6}" y="201" text-anchor="middle">{d}</text>')
 groups=[]
 for r,x,y,i,j,k,p,q,*_ in data(e/'payments.csv'):
    seq=[a[1:4] for a in data(e/'passages.csv') if a[0]==i]
    assert max(a[2] for a in seq)-min(a[2] for a in seq)<=4
    groups.append(dict(r=r,fx=x,fy=y,i=i,j=j,p=p,q=q,seq=seq))
 for k,b in dict(ACTUAL=f'{actual:,}',PRIMARY=primary,FORECASTS=''.join(forecasts),WESTERN=west,BLOCKS=f'{blocks:,}',BARS=''.join(bars),GROUPS=json.dumps(groups,separators=(',',':'))).items():
    assert k in v
    v=v.replace(k,b)
 return v
if __name__=='__main__':
 last=data(e/'lrrll/terminal.csv')
 blocks=sum(int(row.split()[2]) for row in (e/'stages').read_text().splitlines())
 west=' '.join([f'Radius {r} arrived at move {t:,}, with {r-26} LLRR repeats and a break at offset {4*(r-26)+2}.' for r,t,*_ in data(e/'lrrll/records.csv')])
 west+=f' Layer 24 ended at {last[24][3]:,} of {last[24][4]+1:,} visits.'
 (here/'VIEW.html').write_text(view(last[23][5],blocks,west))
