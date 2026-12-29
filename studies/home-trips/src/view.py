from pathlib import Path
from decimal import Decimal as D,getcontext
import csv,sys,json
getcontext().prec=45
base=Path(__file__).resolve().parents[1]
E=base/'evidence'
def rows(p):
 with p.open() as f:return list(csv.DictReader(f))
data={k:[{a:int(v or 0) for a,v in row.items()} for row in rows(E/k/'bands.csv')] for k in ('test','six')}
data["exceptions"]=[{k:int(v) for k,v in r.items()} for r in rows(E/"six"/"flexible.csv") if r["firstFit"]=="3"]
assert len(data["exceptions"])==16 and data["exceptions"][1]["move"]==5340
s=E/'lrrll'
hit=int(rows(s/'terminal.csv')[25]['firstHeavy'])
data['hit']=hit;data['rates']=[]
for label,t,c in [('Same rule',6000000000000,1095147),('LLRRL',10**12,182210),('Four phases',2**40,201509)]:
 pred=D(1960351*t)/c
 data['rates'].append([label,f'{pred:,.3f}',f'{hit-pred:+,.3f}',f'{100*(hit-pred)/pred:+.7f}%'])
data['records']=' '.join('Radius {R} was first reached at move {t:,} at ({x}, {y}), heading west.'.format(t=int(r['T']),**r) for r in rows(s/'records.csv'))
p=base/'VIEW.html'
out=Path(__file__).with_name('view.html.in').read_text().replace('DATA_JSON',json.dumps(data,separators=(',',':')))
if '--write' in sys.argv:p.write_text(out)
else:assert p.read_text()==out
