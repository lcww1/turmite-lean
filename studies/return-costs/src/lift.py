"""Lift the published 26-entry example through one more blank interior column.
All decisions after starting an excursion are compulsory. No control at x>=-1.
"""
from pathlib import Path
from collections import defaultdict,Counter
import sys,csv,io
if not __debug__:raise RuntimeError('assertions required')
target='00000010000122112222132222'
exits=[2,2,2,2,2,2,4,4,0,2,0,2,6,6,6,6,6,6,6,2,2,6,6,4,4,4]
# Supplied row sequence for x=-1, excluding remote preparation.
rows=list(map(int,'0224444202266664444422888866666448888866600000000000002222266200244444220222422444888886664444444222444448888864446664466444422244446'))
def lift(seq):
    # Add preparatory west exits in both outer strips. Each call on an odd
    # corner must leave west. If needed, feed the other side first.
    b=defaultdict(int);schedule=[];prefix=[];leaks=[]
    def blink(y):b[y]=(b[y]+1)%5
    def right(y):return b[y] in (2,3)
    def still(y,v):
        o=y+v
        while right(o)==(v==1):
            e=o+v
            if (1-2*right(e))==v:still(e,v)
            else:
                blink(e);blink(o);schedule.append(e)
        blink(y);blink(o);schedule.append(y)
    def feed(y,east):
        dir=(1-2*right(y))*(1 if east else -1)
        z=y+dir
        if z not in range(1,8):
            leaks.append(z)
            if not east:root=schedule.pop()
            still(y,dir)
            if not east:schedule[-1]=root
            return
        if east:schedule.append(y)
        jump=(right(z)==(dir>0))
        blink(y);blink(z)
        if jump:
            p=len(prefix)
            assert z==2*int(target[p])+1,(prefix,z,p)
            prefix.append(z)
            if p+1<len(target):feed(exits[p],False)
    for y in seq:feed(y,True)
    assert len(prefix)==26
    return schedule,leaks
def walk(schedule):
    # Separate physical ant. No port abstraction or reflection.
    board=defaultdict(int);trace=[];arr=[];steps=[];gap=[]
    for i,row in enumerate(schedule):
        x,y,d=-1,row,1;assert y%2==0
        if i:gap.append(abs(row-last))
        t=len(trace)
        while x>=-1:
            if x==0 and d==1:
                arr.append(y)
                assert len(arr)<=26
            c=board[x,y]
            trace.append((i+1,len(trace)+1,x,y,d,c))
            board[x,y]=(c+1)%5
            d=(d+(-1 if c in [0,1,4] else 1))%4
            x+=(0,1,0,-1)[d];y+=(1,0,-1,0)[d]
            if x==-1 and d==3 and len(arr)==26:break
        if i+1<len(schedule):assert x==-2 and d==3
        else:assert (x,y,d)==(-1,4,3)
        steps.append(len(trace)-t);last=y
    assert arr==[2*int(i)+1 for i in target]
    val=[0,-2,-4,-1,2]
    assert sum(x>=0 for _,_,x,*_ in trace)==108
    print('inputs',len(schedule),'rows',min(schedule),max(schedule),'moves',len(trace),'in collar',len(trace)-108,'range',min(y for _,_,_,y,*_ in trace),max(y for _,_,_,y,*_ in trace))
    print('loss by column',[(x,sum(val[c] for (a,y),c in board.items() if a==x)) for x in (-1,0,1)])
    print('unpaid vertical gap',sum(gap),'largest',max(gap),'pose',last)
    return trace
def cases():
 s,l=lift(rows)
 assert Counter(l)=={-1:8,9:11}
 return [s,s[:-1]+[16]*4+s[-1:]]
def check(base,e):
 for i,s in enumerate(cases()):
    t=walk(s)
    flights=[];counts=Counter()
    for _,_,x,y,d,c in t:
        counts[x,y]+=1
        if x>=0:
            if x==0 and d==1:flights.append([])
            a=flights[-1]
            a.append((len(flights),len(a)+1,x,y,'NESW'[d],c))
    obs=[tuple(map(str,r)) for flight in flights for r in flight]
    ref=list(csv.reader((base/'studies/west-returns/evidence/driven.csv').open()))[1:]
    assert obs==list(map(tuple,ref))
    assert [2*int(k)+1 for k in target]==[f[0][3] for f in flights]
    assert exits==[f[-1][3] for f in flights] and all(f[-1][2]==0 for f in flights)
    scores=[sum([0,-2,-4,-1,2][n%5] for (a,y),n in counts.items() if a==x) for x in (-1,0,1)]
    assert (len(s),len(t),scores)==(198+4*i,554+8*i,[-17+4*i,10,4])
    def save(name,data):
        if '--write' in sys.argv:(e/name).write_text(data)
        assert (e/name).read_text()==data
    save(f'rows{len(s)}.txt',' '.join(map(str,s))+'\n')
    save(f'trace{len(s)}.csv','input,move,x,y,d,old\n'+''.join(','.join(map(str,r))+'\n' for r in t))
    print('All 108 projected reads match; signed loss',sum(scores))
if __name__=='__main__':check(Path(sys.argv[1]),Path(__file__).resolve().parents[1]/'evidence')
