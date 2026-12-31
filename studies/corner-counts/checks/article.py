"""Check the arithmetic and examples in sections 2–4 of the manuscript.

This straight walk uses complex coordinates and the physical rule only.
It reads the base signatures and the 296-row CSV for comparison. It imports
neither the catalogue builder nor its counting formula.
"""
import csv
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = 'RRRRLL'
DOUBLE = 'RRRRRRRRLLLL'
A,B,C,D = (0,1,1-1j,-1j)
POSES = {(A,1j):'N', (B,1):'E', (C,-1j):'S', (D,-1):'W'}
ENTRIES = {(A,1j):'A', (A,-1j):'a', (B,1):'B', (B,-1):'b'}


def require(p, error):
    if not p:
        raise ValueError(error)


def walk(word, steps):
    # Emit pre-move observations, including an extra endpoint for lap checks.
    grid = defaultdict(int)
    p, heading = A,1j
    for t in range(steps+1):
        yield (p, heading), (grid[A], grid[B], grid[C], grid[D])
        if t == steps:
            break
        index = grid[p]
        heading *= -1j if word[index] == 'R' else 1j
        grid[p] = (index+1) % len(word)
        p += heading


def main():
    base = list(walk(BASE,14840))
    expanded = list(walk(DOUBLE,29680))
    returns = [t for t,(p,_) in enumerate(base) if p==(A,1j)]
    require(returns[0]==0 and returns[-1]==14840,'base endpoint')
    require(expanded[-1][0]==(A,1j),'double endpoint')
    first = {}
    for start, end in zip(returns,returns[1:]):
        i,j,c,d = base[start][1]
        require((c,d)==(j,i),'return symmetry')
        entries = ''.join(ENTRIES.get(p,'') for p,_ in base[start:end])
        first.setdefault((i,j,entries),(start,end))
    with open(HERE/'first-laps.csv',newline='') as f:
        expected = {(int(i),int(j),s):(int(x),int(y)) for w,i,j,s,x,y in list(csv.reader(f))[1:] if w==BASE}
    require(len(first)==len(expected)==57 and first==expected,'signature witnesses')
    require(first[0,4,'ABab']==(8284,8344),'worked example lap')
    require(first[4,5,'A']==(14836,14840),'final lap')
    # Sample both copies of the first completed witness for each signature.
    # Heading rows are read straight from the doubled trajectory.
    distinct = defaultdict(set)
    raw = Counter()
    table = Counter()
    example = []
    for (i,j,s),(x,y) in first.items():
        turns = BASE[i]+BASE[j]
        table[turns]+=1
        for t in range(2*x,2*y):
            pose,row = expanded[t]
            if pose in POSES:
                h=POSES[pose]
                raw[h]+=1
                distinct[turns].add((h,row))
                if (i,j,s)==(0,4,'ABab') and t>=x+y:
                    example.append((h,row))
    require(example==[('N',(2,10,10,2)),('E',(3,10,10,2)),('S',(4,0,10,2)),('W',(4,0,0,3))],
            'second copy example')
    observed={}
    for t,(pose,row) in enumerate(expanded[:-1]):
        if pose in POSES:
            observed.setdefault((POSES[pose],row),t)
    with open(HERE/'records296.csv',newline='') as f:
        rows=list(csv.reader(f))[1:]
    wanted={(h,tuple(map(int,v))):int(t) for t,h,*v in rows}
    require(len(rows)==len(observed)==296 and observed==wanted,'full first-occurrence table')
    require(max(observed.values())==observed['N',(9,10,10,9)]==29676,'last new record')
    allrows=set().union(*distinct.values())
    require(allrows==set(observed) and len(allrows)==sum(map(len,distinct.values())),
            'coverage or pair overlap')
    def counts(dic):
        return tuple(dic[h] for h in 'NESW')
    require(counts(raw)==(114,86,62,86),'raw counts')
    print('Initial turns,signatures,N,E,S,W')
    for pair,answer in zip(('RR','RL','LR','LL'),[(16,32,32,32,32),(18,24,24,12,24),
                                                    (14,20,12,12,12),(9,12,5,6,5)]):
        r=(table[pair],)+counts(Counter(h for h,_ in distinct[pair]))
        require(r==answer,'initial letter table')
        print(pair,*r,sep=',')
    # A hypothetical LR Ab has only the N observation. The first copy
    # coincides with A, while the second would start at two odd indices.
    additions={('N',(2*i+m,2*j+m,2*j+m,2*i+m)) for i in (4,5) for j in range(4)
               for m in (0,1) if i%2==j%2}
    extra=additions-allrows
    require(extra=={('N',v) for v in [(9,1,1,9),(9,5,5,9),(11,3,3,11),(11,7,7,11)]},'plane test')
    print('Rows from the first witness laps, by heading',counts(raw))
    print('Distinct rows by heading',counts(Counter(h for h,_ in allrows)))
    print('Total rows',sum(raw.values()),'distinct',len(allrows),'with excluded case',len(allrows|extra))
    print('Worked example, last witness lap and 296 first-observation times matched.')


if __name__=='__main__':
    main()
