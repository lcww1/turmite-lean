from pathlib import Path
import sys,json,csv,gzip
if not __debug__:raise RuntimeError('enable assertions')
here=Path(__file__).resolve().parents[1]
e=here/'evidence'
def data(path):
 with (gzip.open(path,'rt') if path.suffix=='.gz' else path.open()) as f:return list(csv.DictReader(f))
h=[x for x in data(e/'leaders.csv.gz') if int(x['k'])==1 and int(x['trip3'])<=11]
w=data(e/'test/tight.csv')
sets=[[[int(z[j]) for j in ('faceX','faceY','trip1','trip2','trip3')] for z in group] for group in (h,w)]
assert list(map(len,sets))==[8,2]
a=data(e/'lrrll/terminal.csv');r=data(e/'lrrll/records.csv')
models=[('Same rule',1881951*3000000000000/1026687),('LLRRL',1881951*10**12/342090),('Other four',1881951*2**40/376297)]
actual=int(a[24]['firstHeavy'])
if r:west=f"Radius 53 arrived at move {int(r[0]['T']):,}. The position (−53,32), westward heading and 27 LLRR repeats followed by LLL matched. Against radius 52, the first turn changed at offset 106 and the first position at 107. The next repeat broke at 110."
else:west="Radius 53 had not appeared by six trillion moves. The predicted landing is (−53,32) heading west, followed by 27 LLRR repeats and LLL. The timing is open."
next=f"At six trillion moves layer 25 had {int(a[25]['visits']):,} of 1,960,351 visits. The same-rule projection for qualification is move {1960351*6000000000000/int(a[25]['visits']):,.0f}."
result=(here/'src/view.html.in').read_text().replace('__PAYLOAD__',json.dumps(dict(sets=sets,actual=actual,models=models,west=west,next=next),ensure_ascii=False))
if '--write' in sys.argv:(here/'VIEW.html').write_text(result)
assert (here/'VIEW.html').read_text()==result
print('Reader data match the ledgers and layer table')
