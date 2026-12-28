"""Literal endpoint spot checks. Optional --bridge refers to a private
scratch copy of the Golly bridge, with src/ and a writable rules/ directory.
Never run this in the frozen reference tree. Supply absolute paths."""
from pathlib import Path
import sys,csv,struct,hashlib,json
from collections import Counter
import io
from witness import cases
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
out.append(endpoint('LLRRL',None,0,114))
for name,start,stop in cases:
 out.append(endpoint('LLRRL',ev/(name+'.bin') if start else None,start,stop-start))
for row in csv.DictReader((ev/'lrrll/records.csv').open()):
 r=int(row['R']);t=int(row['T'])
 s=t-(t-3000000000000)%2**20
 out.append(endpoint('LRRLL',ev/f'lrrll/block-{s}.bin',s,t-s+4*(r-26)+3))
if (ev/'lrrll/crossing.csv').exists():
 s,a,z,n=map(int,list(csv.reader((ev/'lrrll/crossing.csv').open()))[1])
 out.append(endpoint('LRRLL',ev/'lrrll/crossing-start.bin',s,n))
save(ev/'endpoints.csv',out)
print('Physical endpoint fingerprints',len(out)-1)
