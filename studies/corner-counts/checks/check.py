"""Reproduce the corner-record experiments. Python 3.9+, standard library, C++17."""
from collections import defaultdict
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

HERE = Path(__file__).resolve().parent
# A = north into (0,0), a = south there, B = east into (1,0), b = west there.
# A and a use the same cell. B and b use the same cell.
OPTIONS = {
    'RR': ('AB',),
    'RL': ('AB','ABa','ABb','ABab'),
    'LR': ('A','AaB','AbaB'),
    'LL': ('A','AaB','Ab','AaBb'),
}


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def catalogue(word):
    """All allowable triples (indices of the upper two cells, local entry list)."""
    require(len(word) > 0 and len(word) % 2 == 0 and
            word[::2] == word[1::2] and set(word) <= set('LR'), word)
    out = set()
    for i, j in product(range(len(word)), repeat=2):
        for p in OPTIONS[word[i] + word[j]]:
            if i % 2 and 'a' in p:
                continue
            if j % 2 and 'B' in p and 'b' in p:
                continue
            if p == 'Ab' and (i-j) % 2:
                continue
            out.add((i,j,p))
    return out


def records(word, k, signatures):
    """List the four pre-move observations for each signature and copy."""
    n = len(word) * k
    sets = [set() for _ in range(4)]
    for i,j,p in signatures:
        x, y = (p.upper().count(t) for t in 'AB')
        for m in range(k):
            a, b = k*i + m*x, k*j + m*y
            def add(h, *v):
                sets[h].add(tuple(z % n for z in v))
            add(0, a, b, b, a)
            if 'B' in p:
                before = p[:p.index('B')].upper()
                u,v = before.count('A'), before.count('B')
                add(1, a+u, b+v, b, a)
                add(3, a+x, b+y, b+y-v, a+x-u)
            if (p[-1],word[j]) in [('B','R'),('b','L')]:
                add(2, a+x, b+y, b, a)
    return sets


def formula(word,k):
    r,l = word.count('R'),word.count('L')
    n = r+l
    north = k*n*n + (k-1)*(7*r*l//4+l*l) - (k%2==0)*(r*l//4) - (k%3==0)*(r*l//2)
    east = k*(r*n + (l//2)*(n+r//2)) + (k-1)*(r*l+l*l//4) - (k%3==0)*(r*l//2)
    south = k*(r*r+3*r*l//2+3*l*l//4)
    return north,east,south,east


def base_walk(word, stop):
    """Trace completed laps of a literal word on an unbounded sparse grid."""
    board = defaultdict(int)
    x=y=h=0
    dx,dy=(0,1,0,-1),(1,0,-1,0)
    seen={}
    cells=((0,0),(1,0),(1,-1),(0,-1))
    case = None
    for t in range(stop+1):
        if x==0 and y==0 and h==0:
            if case is not None:
                signature = i,j,''.join(case)
                seen.setdefault(signature,(start,t))
            start = t
            i,j,c,d = (board[z] for z in cells)
            require(i==d and j==c, ('asymmetric',word,t))
            case=[]
        if t==stop:
            break
        if y==0 and x in (0,1):
            case.append('ABab'[h])
        old=board[x,y]
        h=(h+(1 if word[old]=='R' else 3))%4
        board[x,y]=(old+1)%len(word)
        x+=dx[h]
        y+=dy[h]
    return seen


def direct(exe,word,k,stop):
    expanded = ''.join(a*k for a in word)
    result = subprocess.run([str(exe),expanded,str(stop)],text=True,
                            check=True,stdout=subprocess.PIPE)
    actual = [set() for _ in range(4)]
    last=0
    if word=='RRRRLL' and k==2:
        recorded=[tuple(map(int,line.split())) for line in result.stdout.splitlines()]
        require(len(recorded)==296 and len({r[:5] for r in recorded})==296,'296 witness rows expected')
        table=['time,heading,A,B,C,D']
        for h,a,b,c,d,t in sorted(recorded,key=lambda r:r[-1]):
            table.append(f'{t},{"NESW"[h]},{a},{b},{c},{d}')
        require((HERE/'records296.csv').read_text()=='\n'.join(table)+'\n','296 witness table differs')
    for row in result.stdout.splitlines():
        h,a,b,c,d,t=map(int,row.split())
        actual[h].add((a,b,c,d))
        last=max(t,last)
    return actual,last


# Every specified horizon is an actual base return. Check set equality independently.
WITNESSES = {
    'RRLL':14512,'LLRR':20288,'RRRRLL':14840,'LLRRRR':7512,
    'RRLLLL':2692196,'LLLLRR':2056128,'RRRRRRLL':65488,
    'RRRRRRRRLL':220352,'RRLLRRLLLL':2930896,
    'RRLLRRLL':308976,'RRLLRR':26284,'RRLLLLRRRR':46072,
}


def main():
    print('base,profiles,start_of_last_new_lap,end_of_last_new_lap')
    certificates=['base,i,j,local_entries,first_lap_start,first_lap_end']
    for w,t in WITNESSES.items():
        seen=base_walk(w,t)
        cat=catalogue(w)
        require(seen.keys()==cat and max(seen.values())[1]==t,
                (w,'catalogue coverage mismatch',cat-seen.keys(),seen.keys()-cat))
        print(w,len(seen),*max(seen.values()),sep=',',flush=True)
        for (i,j,entries),(start,end) in sorted(seen.items()):
            certificates.append(f'{w},{i},{j},{entries},{start},{end}')
    witness_text='\n'.join(certificates)+'\n'
    existing=HERE/'first-laps.csv'
    require(existing.is_file(),'expected first-laps.csv')
    require(existing.read_text()==witness_text,'first-lap witnesses differ')
    print('base,k,N,E,S,W,total,last_new_time,checked_moves')
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'direct'
        subprocess.run([os.getenv('CXX','c++'),'-O3','-std=c++17','-Wall','-Wextra',
                        str(HERE/'direct.cpp'),'-o',str(exe)],check=True)
        for w in ['RRRRLL','RRLLLL','RRLL','LLRR','RRRRRRRRLL','RRLLRRLLLL']:
            for k in ([1,2,3,4,5,6,7,8] if w in ['RRRRLL','RRLLLL','RRLL'] else [1,2,3]):
                horizon=k*WITNESSES[w]
                exp=records(w,k,catalogue(w))
                actual,t=direct(exe,w,k,horizon)
                require(actual==exp,(w,k,'record set mismatch'))
                sizes=tuple(map(len,actual))
                require(sizes==formula(w,k),(w,k,sizes))
                print(w,k,*sizes,sum(sizes),t,horizon,sep=',',flush=True)
    # Only the catalogue and count formula are compared here. No walk is assumed to saturate.
    checks=0
    for m in range(1,7):
        for v in product('LR',repeat=m):
            w=''.join(t+t for t in v)
            cat=catalogue(w)
            for k in range(1,13):
                sizes=tuple(map(len,records(w,k,cat)))
                require(sizes==formula(w,k),(w,k,sizes,formula(w,k)))
                checks+=1
    print('Catalogue/formula comparisons passed:',checks)


if __name__=='__main__':
    main()
