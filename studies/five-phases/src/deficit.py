"""Exact prefix and block envelope for the first LLRRL block."""
from pathlib import Path
import sys,struct,csv,re
if not __debug__:raise RuntimeError('assertions required')
base=Path(sys.argv[1])/'deficit'
B=2**18
fmt=struct.Struct('<iiii9216s')
assert (base/'start-0.bin').read_bytes()==bytes(fmt.size)
b=bytearray(9216);x=y=d=R=0
val=[0,-2,-4,-1,2]
ring=[0]*48;peak=[0]*48;outer=-100;inner=-100;positive=0
for t in range(1,B+1):
    j=(y+48)*96+x+48
    r=max(abs(x),abs(x+1),abs(y),abs(y+1))
    c=b[j];b[j]=(c+1)%5
    ring[r]+=val[b[j]]-val[c];peak[r]=max(peak[r],ring[r])
    d=(d+(-1 if 'LLRRL'[c]=='L' else 1))%4
    x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d];R=max(R,abs(x),abs(y))
    v=ring[R+1]
    for h in range(R-1,-1,-1):
        v+=ring[h+1]
        if v>outer:outer=v;w=(t,h,R)
        positive+=v>0
        if 2*h<R:inner=max(inner,v)
assert (base/'end-1.bin').read_bytes()==fmt.pack(x,y,d,0,b)
assert sum(peak)==78 and inner==-2
print('First LLRRL block, worst inner',inner,'worst through R-1',outer,'at T,d,R',w,'positive cases',positive)
if '--first' in sys.argv:sys.exit(0)
def ints(name):
    return [{k:int(v) for k,v in row.items()} for row in csv.DictReader((base/name).open())]
parts=ints('summary.csv');checks=ints('refined.csv')
log=(base/'replay.txt').read_text().splitlines()
assert len(parts)==len(log)==26
assert (outer,w,positive)==(0,(534,4,5),0)
t=nb=0
for i,(s,z) in enumerate(zip(parts,log)):
    assert t==s['start'] and s['end']>t and (s['end']-t+B-1)//B==s['blocks']
    assert t%B==0
    t=s['end'];nb+=s['blocks']
    assert z.startswith(f"Through {t} blocks {s['blocks']} matched GPU ")
    assert z.endswith(f"refined {s['cpuChecked']}, inner bound {s['upper']} outer uncertain {s['outerUncertain']}")
    sample=[a for a in checks if s['start']<=a['start']<t]
    assert len(sample)==s['cpuChecked'] and sample[0]['start']==s['start']
    assert all(a['exact']<=a['bound'] and a['exact']<=s['upper']<0 for a in sample)
    assert s['outerUncertain']==int(i==0)
    if i:
        assert s['outerUpper']<=0
    else:
        assert s['rawUpper']==s['outerUpper']==sample[0]['bound']==sum(peak)
        assert s['upper']==sample[0]['exact']==inner
assert (t,nb)==(10**12,3814698)
print('LLRRL metal logs and bound summaries through',t,'moves with',nb,'blocks and',len(checks),'CPU checks.')
print('No positive signed loss for d<R across the tested interval. Strict negative inner bound.')
