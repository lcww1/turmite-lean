"""Validate the additional LLRRL run against 350 groups of GPU block checks."""
from pathlib import Path
import gzip,struct,sys
from collections import Counter
if not __debug__:raise RuntimeError('enable assertions')
D=Path(__file__).resolve().parents[1]/'evidence'
base=Path(sys.argv[1]) if len(sys.argv)>1 else D.parent/'original/study'
def hits(p):
  c=Counter()
  with gzip.open(p/'sites.csv.gz','rt') as f:
    next(f)
    for line in f:
        x,y,n=map(int,line.split(','))
        r=max(-x,x+1,-y,y+1)
        c[r]+=2*(n//5)+min(2,max(0,n%5-2))
        if r>=22:c[0]+=n
  return c
def main():
 p=D/'fortyeight'
 tot=hits(p);tot.subtract(hits(base/'evidence/twentyfour'))
 got=Counter();t=24000000000000;blocks=0
 with (p/'metal.txt').open() as src:
    for i,line in enumerate((p/'jobs').read_text().splitlines(),1):
        j,a,b=map(int,line.split())
        assert i==j and t==a and b>a
        n=(b-a+2**24-1)//2**24;blocks+=n
        desc=next(src).strip()
        assert desc.startswith(f'LLRRL Metal matched {b-a} moves in {n} blocks, end ')
        for r in range(48):
            k,v=map(int,next(src).split(','))
            assert k==r
            got[r]+=v
        t=b
    assert src.read()=='' and t==48000000000000
 x,y,d,pad=struct.unpack_from('<4i',(p/'test.end').read_bytes())
 assert desc.endswith(f'end {x} {y} {d}') and not pad and tot==got
 with gzip.open(p/'firstfour.csv.gz','rb') as later,gzip.open(base/'evidence/twentyfour/firstfour.csv.gz','rb') as early:
    for line in early:assert next(later)==line
 print('Additional blocks',blocks,'confirmed to',t,'all totals, prefix and final pose matched',x,y,d)
if __name__=='__main__':main()
