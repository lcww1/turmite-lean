"""Run python3 Bounds.py next to Box.csv. All comparisons are rational.
Intervals for dynamic rates are conditional on the proposed argument.
"""
from fractions import Fraction as F
from collections import defaultdict
import csv
boxes = defaultdict(list)
with open('Box.csv') as src:
    for row in list(csv.reader(src))[1:]:
        w,h,k,left,right = map(int,row)
        boxes[w,h].append((k,left,right))
def plus(box,a):
    p,q = a.numerator,a.denominator-a.numerator
    z = m = 0
    for k,left,right in boxes[box]:
        f = p**k*q**(box[0]*box[1]-k)
        z += (right+left)*f
        m += (right-left)*f
    return F(m,z)
def interval(a):
    d,b = 2*a-1,1-a
    prior = d/(4*(1-2*b*b/(1+a*a)))
    hi = min(plus(box,a) for box in boxes)
    lo = max(-plus(box,b) for box in boxes)
    assert hi>=max(lo,d)
    return prior,max(prior,d/(4*hi)),d/(4*max(d,lo))
if __name__=='__main__':
    for p in ['51/100','11/20','3/5','2/3','7/10','3/4','4/5','9/10','19/20','99/100']:
        print(p,*['%.9f'%float(x) for x in interval(F(p))])
