"""Offline explorer. Run from the study root. No network or third-party assets."""
import csv,json
from pathlib import Path
root=Path('evidence')
def data(f):
    with (root/f).open() as h:return list(csv.DictReader(h))
W='LLLRR LLRRL LRRLL RRLLL RLLLR'.split()
panels={}
for r in data('comparison.csv'):
    if r['mode']=='fixed':continue
    key=r['mode']+str(int(r['end']).bit_length()-1)
    panels[key]=dict(n=int(r['end'])-int(r['start']),f=float(r['faceTV']),l=float(r['layerTV']),s=float(r['spread12']),rows=[])
for r in data('layer_counts.csv'):
    if r['mode']=='fixed':continue
    panels[r['mode']+str(int(r['end']).bit_length()-1)]['rows'].append([int(r[w]) for w in W])
trace=data('lrrll/double.csv')
events=[]
for r in data('lrrll/records.csv'):
    k=int(r['T'])+1-int(trace[0]['move'])
    events.append([[int(v[x]) for x in ['move','x','y','heading','colour']] for v in trace[k:k+95]])
html=(Path('src')/'viewer.html').read_text()
Path('VIEW.html').write_text(html.replace('PAYLOAD',json.dumps([W,panels,events],separators=(',',':'))))
