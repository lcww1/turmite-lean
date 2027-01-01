"""Compare onset lap 21 with the reference rows at lap 64, including all later laps."""
from certify import certify, fresh, samples
import csv

def main():
    with open('certified.csv') as f:
        ref={(int(r['row']),int(r['phase'])):r for r in csv.DictReader(f)}
    assert len(ref)==1496
    total=0
    for row in samples():
        for j in fresh:
            i,_,t,x,y,out,u,xx,yy,ex,ey=certify(row,j,21)
            r=ref[i,j]
            assert out==r['outcome'] and (ex,ey)==(int(r['dx']),int(r['dy']))
            assert (t+43*104,x+43*2,y+43*row[2])==tuple(int(r[a]) for a in ['read','mx','my'])
            if out=='return':
                assert u+43*208==int(r['handoff']) and yy+43*(row[2]+ey)==int(r['y'])
            total+=1
    print('Onset lap 21 verified',total)
if __name__=='__main__':main()
