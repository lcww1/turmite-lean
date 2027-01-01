"""Check the page 5 counterexample to (C) directly from the blank start."""
if not __debug__: raise RuntimeError("run without -O")
from collections import Counter
dirs=(1,1j,-1,-1j)
def edges(E):
 return sum((p+d in E) for p in E for d in (1,1j))
def corners(E):
 return {p for p in E if any(p+d not in E and p+d*1j not in E for d in dirs)}
p=0;h=1j;n=Counter();path=[];ret=[0];new=[];num=0
while len(path)<1720:
 path.append(p)
 n[p]+=1
 h*=1j if n[p]%4 in (1,2) else -1j
 p+=h
 if (p,h)==(0,1j):
  ret.append(len(path));new.append(len(n)-num);num=len(n)
s=ret.index(1204);assert ret[-1]==1720 and new[s-1]>0 and all(x==0 for x in new[s:])
before=set(path[:1204]);segment=path[1204:]
assert before==set(path)
J=sum(p in corners(before) for p in segment)
G=len(segment)-J
assert (len(before),edges(before),len(ret)-s-1,J,G)==(94,167,43,0,516)
assert G>2*edges(before)*(J+1)
print('preceding',ret[s-1],ret[s],new[s-1],'new sites')
print('start and end lap indices',s,len(ret)-1,'returns',ret[s:])
print('corners',sorted((int(c.real),int(c.imag)) for c in corners(before)))
print('E size',len(before),'edges',edges(before),'J',J,'G',G,'RHS',2*edges(before)*(J+1))
assert 1540 in ret and 1540-1204>2*edges(before)
print('visits in segment',len(set(segment)), 'first and last north returns',ret[s],ret[-1])
