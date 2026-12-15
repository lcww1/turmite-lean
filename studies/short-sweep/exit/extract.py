"""Read a native SW12-1 checkpoint without allocating a full plane."""
import ctypes as ct
from ctypes.util import find_library
import hashlib,struct,zlib,csv,sys
from pathlib import Path

CHECKPOINT='53996ef0104c73e9abadd6a7ea55c443533cddb7db1170be1a5694abbc58f4e7'
WORD='LRRLRLLR'
T=3623952824064
X,Y,D=19720,-31748,2
P=1580
RX,RY=8,-8
V=((0,1),(1,0),(0,-1),(-1,0))

def extract(path, radius=128):
    zstd=ct.CDLL(find_library('zstd') or '/opt/homebrew/lib/libzstd.dylib')
    dec=zstd.ZSTD_decompress
    dec.argtypes=(ct.c_void_p,ct.c_size_t,ct.c_void_p,ct.c_size_t)
    dec.restype=ct.c_size_t
    with Path(path).open('rb') as f:
        sha=hashlib.sha256()
        crc=0
        def read(n):
            nonlocal crc
            data=f.read(n)
            assert len(data)==n
            crc=zlib.crc32(data,crc)
            sha.update(data)
            return data
        def size(): return struct.unpack('<Q',read(8))[0]
        magic=f'SW12-1 {WORD}\n'.encode()
        assert read(len(magic))==magic
        t,n,x,y,h,l,r,b,u=struct.unpack('<qq7i4x',read(48))
        assert (t,n,x,y,h,l,r,b,u)==(T,623826624,X,Y,D,-14334,19728,-31748,14069)
        history=size()
        assert history<100000
        read(history)
        width=r-l+1
        buf=ct.create_string_buffer(64*width)
        patch={}
        total=0
        for row in range(b,u+1,64):
            nrows=min(64,u-row+1)
            nbytes=size()
            assert 0<nbytes<=2*64*width
            raw=read(nbytes)
            assert dec(buf,len(buf),raw,nbytes)==nrows*width
            block=buf.raw[:nrows*width]
            total+=len(block)-block.count(0)
            for j in range(max(row,Y-radius),min(row+nrows,Y+radius+1)):
                for i in range(max(l,X-radius),min(r+1,X+radius+1)):
                    q=block[width*(j-row)+i-l]
                    assert 0<=q<=len(WORD)
                    if q:patch[i,j]=q
        checked=crc
        assert struct.unpack('<I',read(4))[0]==checked
        assert f.read()==b'' and sha.hexdigest()==CHECKPOINT
        assert total==n and (X,Y) not in patch
    print('checkpoint',sha.hexdigest(),hex(checked),'nonzero',total)
    return patch

def lap(patch):
    values={z:a%len(WORD)for z,a in patch.items()}
    x,y,h=X,Y,D
    trace=[]
    for i in range(P):
        assert abs(x-X)<128 and abs(y-Y)<128
        old=values.get((x,y),0)
        trace.append((x,y,h,old))
        h=(h+(1 if WORD[old]=='R' else -1))%4
        values[x,y]=(old+1)%len(WORD)
        x+=V[h][0]; y+=V[h][1]
    assert (x,y,h)==(X+RX,Y+RY,D)
    return trace,values

def zone(patch):
    trace,values=lap(patch)
    footprint={p[:2]for p in trace}
    L,R=min(x for x,y in footprint),max(max(x for x,y in footprint),19728)
    B,U=min(min(y for x,y in footprint),-31748),max(y for x,y in footprint)
    mask=set()
    for x,y in footprint:
        while x<=R and y>=B:
            mask.add((x,y))
            assert patch.get((x,y),0)%8==values.get((x+RX,y+RY),0)
            x+=RX;y+=RY
    rows=[(x,y,int((x,y) in footprint),patch.get((x,y),0)) for x,y in sorted(mask)]
    print('panel',L,R,B,U,'footprint',len(footprint),'zone',len(mask),
          'seed',sum(old%8>0 for _,_,_,old in rows),'history',sum(old>0 for _,_,_,old in rows))
    from collections import Counter
    print('incoming',Counter(old for _,_,_,old in rows),'reads',Counter(a[3] for a in trace))
    return rows

if __name__=='__main__':
    rows=zone(extract(sys.argv[1]))
    with Path(sys.argv[2]).open('x') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(('x','y','departure','stored'))
        writer.writerows(rows)
