"""Make a CSV of conservative intervals. The dynamic interpretation is conditional."""
from Strip import F,bound
import csv
def down(x):return x.numerator*10**11//x.denominator
def fmt(n):return '0.'+str(n).zfill(11)
with open('Intervals.csv','w') as file:
    out=csv.writer(file)
    out.writerow(['p','width','height','lower_down','upper_up'])
    for p in map(F,['2/3','3/5','3/4']):
        prev=0,1
        for w,h in [(8,4),(16,6),(32,8),(48,10)]+([(64,12)] if p==F(2,3) else []):
            lo,hi=bound(w,h,p)
            assert prev[0]<=lo<=hi<=prev[1]
            prev=lo,hi
            out.writerow([str(p),w,h,fmt(down(lo)),fmt(-down(-hi))])
            file.flush()
