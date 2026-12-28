"""Create a compact independent event witness. Drop a ring after it and all
inner rings have crossed 20000 times.
Encoding is ULEB128(move delta), x+48, y+48 with bit 7 for S/W.
The parity of x+y provides the second heading bit. Old colours are rebuilt.
"""
from accounts import *
import lzma
def put():
 ycount=[0]*49;g=Counter();floor=1;last=0;blob=bytearray()
 with gzip.open(sys.argv[1],'rt') as f:
    next(f)
    for line in f:
        t,x,y,d,c,r,w=map(int,line.split(','))
        if r<floor:continue
        assert t>last and (x+y)%2==d%2 and g[x,y]%5==c
        g[x,y]+=1
        delta=t-last
        while delta>=128:
            blob.append(128+delta%128);delta//=128
        blob.extend((delta,x+48,y+48+(d//2)*128));last=t
        if c in (2,3):ycount[r]+=1
        while floor<38 and ycount[floor]>=20000:floor+=1
 print('Final floor',floor,'raw',len(blob))
 dst=ev/'prefix.xz'
 if '--write' in sys.argv:dst.write_bytes(lzma.compress(blob,preset=5))
 assert lzma.decompress(dst.read_bytes())==blob

def read(path):
 it=iter(lzma.decompress(path.read_bytes()))
 t=0
 for a in it:
    delta=0;k=0
    while a&128:
        delta+=(a-128)<<k;k+=7;a=next(it)
    t+=delta+(a<<k)
    x=next(it)-48;byte=next(it);y=byte%128-48
    d=(x+y)%2+2*(byte//128)
    yield t,x,y,d
if __name__=='__main__':put()
