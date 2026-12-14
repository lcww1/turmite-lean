"""Find runs of matching triples for two adjacent lengths at equal right counts."""
def trace(n, total):
    m=n-2
    field={}
    x=y=h=t=0
    dx=[0,1,0,-1]
    dy=[1,0,-1,0]
    for i in range(total):
        cells=[]
        for j in range(4):
            cells.append((x,y))
            h=(h-1)%4
            x+=dx[h]
            y+=dy[h]
        ds=[field.get(p,m) for p in cells]
        w=min(range(4),key=ds.__getitem__)
        q=ds[w]
        assert not i or ds[3]==m+1
        sig=tuple(min(2*d,2*(m+1-d)+1) for d in ds[:3])
        yield (w,sig,(x,y,h,t),ds)
        for j,p in enumerate(cells):
            field[p]=m+1 if j==w else ds[j]-q-int(j<w)
        h=(h-w+1)%4
        x=cells[w][0]+dx[h]
        y=cells[w][1]+dy[h]
        t+=4*q+w+1

if __name__=='__main__':
    depth=None
    start=None
    runs=[]
    for i,(a,b) in enumerate(zip(trace(63,134277),trace(64,134277))):
        if depth is None:
            if a[0]!=b[0]:
                print('split',i,a,b)
                depth=i
        elif a[1]==b[1]:
            if start is None:
                start=i
                first=a,b
        elif start is not None:
            runs.append((i-start,start,first))
            start=None
    print('longest closed runs',sorted(runs,reverse=True)[:5])
