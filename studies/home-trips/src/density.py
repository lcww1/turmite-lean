"""Recheck the most crowded block of eligible trips and extract the out-of-sample pair."""
from collections import defaultdict
from bisect import insort
from pathlib import Path
from pairs import rows
from leaders import write
import csv,sys
E=Path(__file__).resolve().parents[1]/'evidence'
def main():
 for p in [E/'test']:
    with (p/'limits.csv').open() as f:limits={int(r['ring']):r for r in csv.DictReader(f)}
    L=defaultdict(list)
    for row in rows(p/'leaders.csv.gz'):
        k,h,x,y,u,v,t1,t2,t3,a,b,c,j,F=row
        L[k].append((a+1,c-1))
    # 9 * confined <= 8 * length for all intervals, tested in reverse
    # start-date order. A putative excess must lie within 9N/8 trips.
    for k,intervals in L.items():
        right=[];total=len(intervals)
        for a,b in sorted(intervals,reverse=True):
            insort(right,b)
            for i,r in enumerate(right,1):
                if 8*(r+1-a)>=9*total:break
                assert 9*i<=8*(r+1-a)
        if k==1:assert sum(2<=a and b<=10 for a,b in intervals)==8
    print('Exact maximum whole-block load 8/9, starts at trip 2, ring 1;',len(L),'rings')
if __name__=='__main__':main()
