from pathlib import Path
import csv,json,sys
root=Path(__file__).resolve().parents[1]
tables={}
for t,f in [('shared','shared'),('events','events'),('intervals','intervals'),('trips','six-trips'),('reserves','reserves')]:
 with (root/'evidence'/(f+'.csv')).open() as s:tables[t]=list(csv.DictReader(s))
h=Path(__file__).with_name('view.html.in').read_text().replace('REPLAY_DATA',json.dumps(tables,separators=(',',':')))
p=root/'SIX.html'
if '--write' in sys.argv:p.write_text(h)
assert p.read_text()==h
