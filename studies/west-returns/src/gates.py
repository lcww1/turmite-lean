"""Compare first affected right turns to first face visits and tightest margins."""
from pathlib import Path
import csv,sys,io
if not __debug__:raise RuntimeError("Enable assertions")
E=Path(__file__).resolve().parents[1]/'evidence'
faces=list(csv.DictReader(open(Path(sys.argv[1])/'studies/layer-visits/llrrl/terminal.csv')))
near={};gates={}
for line in (E/'stress.txt').read_text().splitlines():
 a=line.split()
 if a[0]=='cut':near[int(a[1]),int(a[3])]=(-int(a[5]),int(a[7]))
 if a[0]=='gate':gates[int(a[1])]=(int(a[3]),-int(a[5]))
assert len(gates)==27
buf=io.StringIO()
w=csv.writer(buf,lineterminator='\n')
w.writerow('cut firstRight startReserve leastReserve earliestAtLeastReserve elapsed oldColour'.split())
minima=[];intervals=[]
for d in range(27):
 t,v=gates[d]
 assert int(faces[d+1]['firstVisit'])==t+1 and v>=4
 m,u,c=min((*near[d,c],c) for c in (2,3))
 assert m<=v and u>=t and m>=16
 minima.append(v-m);intervals.append((u-t,d))
 w.writerow((d,t,v,m,u,u-t,c))
print('First exit time matched next face on',len(minima),'cuts. Tightest at first',minima.count(0),
      'strictly tighter later',sum(v>0 for v in minima),'largest fall',max(minima),'longest lag and cut',max(intervals))
target=E/'gates.csv'
if '--write' in sys.argv:target.write_text(buf.getvalue())
else:assert target.read_text()==buf.getvalue()
