"""Evaluate the verified bound with integers. Run with an optional move count."""
from sys import argv
from itertools import count
def bounds():
    n=1
    for i in count(1):
        n+=4*((3*n+71*i+227)//104)-3
        yield i+1,n,(5*n+3*(i+1)+7)//2

def first_above(t):
    return next(r for r in bounds() if r[2]>t)

if __name__=="__main__":
    for t in ([int(x) for x in argv[1:]] or [10**k for k in (6,9,12,15,18,21,30,50,100)]):
        d,n,m=first_above(t)
        print(t,d-1,d,n,m)
