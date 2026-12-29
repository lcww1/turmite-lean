"""Literal endpoint spot checks. Optional --bridge refers to a private
scratch copy of the Golly bridge, with src/ and a writable rules/ directory.
Never run this in the frozen reference tree. Supply absolute paths."""
from pathlib import Path
import sys,csv,struct,hashlib,json
from collections import Counter
import io
if not __debug__:raise RuntimeError('enable assertions')
def save(p,rows):
 f=io.StringIO();csv.writer(f,lineterminator='\n').writerows(rows)
 if '--write' in sys.argv:p.write_text(f.getvalue())
 assert p.read_text()==f.getvalue()
ev=Path(__file__).resolve().parents[1]/'evidence'
if '--bridge' in sys.argv:
 scratch=Path(sys.argv[sys.argv.index('--bridge')+1]).resolve()
 sys.path.insert(0,str(scratch/'src'))
 import bridge
def endpoint(word,seed,t,n):
 if seed:
    raw=seed.read_bytes()
    w={16400:128,9232:96}[len(raw)]
    x,y,d,p=struct.unpack_from('<iiii',raw);assert not p
    g=Counter({(j%w-w//2,j//w-w//2):c for j,c in enumerate(raw[16:]) if c})
 else:g=Counter();x=y=d=0
 def state(s):
    return dict(format='turmite-golly-state-v1',rule=word,step=s,head=[x,y,d,1],cells=sorted([a,b,c] for (a,b),c in g.items() if c))
 start=state(t)
 for _ in range(n):
    c=g[x,y];g[x,y]=(c+1)%5
    d=(d+(1 if word[c]=='R' else -1))%4
    x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
 ref=state(t+n)
 if '--bridge' in sys.argv:
    proc,got=bridge.run_golly(start,t+n,scratch/f'{word}-{t+n}',monitor=False)
    assert got['step']==t+n and got['head']==ref['head'] and sorted(got['cells'])==ref['cells'] and got['rule']==word
    print('Golly RuleLoader 5.0 PASS',word,t,t+n,len(got['cells']),flush=True)
 h=hashlib.sha256(json.dumps(ref,separators=(',',':'),sort_keys=True).encode()).hexdigest()
 return [word,t,n,t+n,x,y,d,len(ref['cells']),h]
out=[['word','from','moves','to','x','y','d','nonzero','endpointSHA256']]
if '--west' in sys.argv:
 s=13477353406464
 for e in (13477354072661,13477354072759,s+1048576):
    out.append(endpoint('LRRLL',ev/'lrrll/block-13477353406464.bin',s,e-s))
 save(ev/'westcheck.csv',out)
elif '--layer' in sys.argv:
 s,a,z,n=map(int,list(csv.reader((ev/'lrrll/crossing.csv').open()))[1])
 first=int((ev/'crossing.txt').read_text().split('Independent endpoint matched ')[1].split()[0])
 for e in [first-1,first,s+n]:
    assert s<=e<=s+n
    out.append(endpoint('LRRLL',ev/'lrrll/crossing-start.bin',s,e-s))
 save(ev/'crosschecks.csv',out)
else:
 moves=[5336,5340,46098,46102,46106,46110,46585,46590,51792,51796,51805,51809,56747,56751,56760,59970]
 for m in sorted(set([i for t in moves for i in [t-1,t]]+[5359,5360,5539,5540,52703,52704,62240,62241,142867])):
    out.append(endpoint('LLRRL',None,0,m))
 save(ev/'endpoints.csv',out)
print('Physical endpoint fingerprints',len(out)-1)
