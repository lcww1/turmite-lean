#!/usr/bin/env python3
"""Optional, independent inspection of the supplied row data. No Lean dependencies."""
import re
from pathlib import Path
from collections import Counter

def require(condition, message):
    if not condition:
        raise ValueError(message)

rows = []
for b, chunk in re.findall(r'def [tz](\d+) : List Row := rowData "([^"]+)"',
                          Path(__file__).with_name("Compact.lean").read_text()+"".join(
                              Path(__file__).with_name(f"Roster{i}.lean").read_text() for i in range(11))+"".join(
                              Path(__file__).with_name(f"Batch{i}.lean").read_text() for i in range(24))+"".join(
                              Path(__file__).with_name(f"Table{i}.lean").read_text() for i in range(25))+"".join(
                              Path(__file__).with_name(f"Sheet{i}.lean").read_text() for i in range(53))):
    require(16*int(b) == (len(rows) if len(rows)<33628 else len(rows)-33628 if len(rows)<138834 else len(rows)-138834 if len(rows)<378281 else len(rows)-378281 if len(rows)<505801 else len(rows)-505801), "nonconsecutive block")
    for record in chunk.split(";"):
        rows.append(record)

from functools import lru_cache

@lru_cache(maxsize=24576)
def decode(index):
    record=rows[index]
    a, b = record.split(":")
    budget, *words = map(int, a.split())
    sites, rooms = {}, {}
    for word in words:
        x, y, v = word//512-32, word//8%64-32, word%8
        require(1 <= v <= 5 and max(abs(x),abs(y)) <= 29, "bad fact")
        dest = sites if v < 4 else rooms
        require((x,y) not in dest, "duplicate mark")
        dest[x,y] = v
    return budget, sites, rooms, list(map(int,b.split()))

# The current room occupies [0,1]^2 in the local frame. Project updated
# facts forward into the successor frame, with the entry site at (0,1).
corners = [(0,0),(1,0),(1,1),(0,1)]
def rotate(point, exit_index, room):
    x,y = point
    for _ in range(exit_index):
        x,y = y, (0 if room else 1)-x
    return -y-int(room), x+1

def complete(s):
    s = dict(s)
    unknown = [z for z in corners if z not in s]
    parity = sum(s.get(z) == 2 for z in corners) % 2
    if not unknown and parity == 0:
        return None
    if len(unknown) == 1:
        s[unknown[0]] = 1 if parity else 2
    return s

stats = Counter()
facts=0
for index in range(len(rows)):
    budget, known, rooms, links = decode(index)
    facts += len(known)+len(rooms)
    s = dict(known)
    cursor = 0
    for k,z in enumerate(corners):
        s = complete(s)
        if s is None:
            break
        v = s.get(z,0)
        across = rooms.get((2*z[0]-1,2*z[1]-1))
        for before,after in [(1,2),(2,3)]:
            if v not in (0,before):
                continue
            assumed = dict(s)
            assumed[z] = before
            updated = complete(assumed)
            if updated is None:
                continue
            if across != 4:
                require(budget+18 >= 78, (index,k,"exit"))
                stats["exit checks"] += 1
            if across == 5:
                continue
            updated[z] = after
            sites2 = {rotate(p,k,False): w for p,w in updated.items()}
            rooms2 = {rotate(p,k,True): w for p,w in rooms.items()}
            rooms2[rotate((0,0),k,True)] = 4
            child = links[cursor]
            cursor += 1
            require(0<=child<33628 or 1000000<=child<1105206 or 2000000<=child<2239447 or 3000000<=child<3127520 or 4000000<=child<4000000+len(rows)-505801, "invalid index")
            c2, ss, rr, _ = decode(child if child<1000000 else child-1000000+33628 if child<2000000 else child-2000000+138834 if child<3000000 else child-3000000+378281 if child<4000000 else child-4000000+505801)
            require(c2 <= budget+18, (index,k,child,"budget"))
            for p,w in ss.items():
                require(sites2.get(p)==w or (w==1 and sites2.get(p)==3),
                        (index,k,child,p,"site"))
            for p,w in rr.items():
                require(rooms2.get(p)==w, (index,k,child,p,"room"))
            stats["links"] += 1
        if v == 2:
            break
        s[z] = 1
        if complete(s) is None:
            break
        require(k < 3 and budget >= 13, (index,k,"right"))
        if index<33628 or across != 5:
            budget -= 13
    require(cursor == len(links), (index,"unused links"))


    if decode(index)[0] < 100:
        require(known.get((0,1)) in (1,3) or any(known.get(p)==2 for p in corners[:3]) or
                known.get((0,2))==2 or known.get((0,3))==2 or
                known.get((0,4))==2 or rooms.get((4,4))==5 or
                any(rooms.get((2*x-1,2*y-1))==5 for x,y in corners), (index,"reserve"))
    if decode(index)[0] < 106:
        require(known.get((0,1)) in (1,3) or any(known.get(p)==2 for p in corners[:3]) or
                any(known.get((0,y))==2 for y in (2,3,4,5)) or known.get((2,3))==2 or
                known.get((0,2))==3 or rooms.get((4,4))==5 or rooms.get((-2,2))==5 or
                any(rooms.get((2*x-1,2*y-1))==5 for x,y in corners) or
                (known.get((-1,2))==2 and any(known.get((-1,y))==2 for y in (3,5))),
                (index,"paired reserve"))
for j in range(4):
    c,s,r,_=decode(138834+j)
    require(c<=91 and s=={(0,1):2+j//2} and all(v==5 and (x<0 if j%2==0 else y>0) for (x,y),v in r.items()), "gate")
    c,s,r,_=decode(378281+j)
    require(c<=90 and s=={(0,1):2+j//2}, "last gate")
    for (x,y),v in r.items():
        outside = x<0 if j%2==0 else y>0
        require((v==5 and outside) or (v==4 and not outside and (x+y)%2==0), "gate geometry")
    c,s,r,_=decode(505801+j)
    require(c<=87 and s=={(0,1):2+j//2}, "extended gate")
    for (x,y),v in r.items():
        outside = x<0 if j%2==0 else y>0
        require((v==5 and outside) or (v==4 and not outside and (x+y)%2==0), "extended geometry")
print("rows",len(rows))
print("facts",facts)
print(stats)
c=1
for i in range(2,206):
    e=max(1,(3*c+39*(i-1)+(158 if i==2 else 170)+53)//54)
    c+=2*e-1
    if i>=204:
        print("height",i,"switches",c,"moves",(5*c+3*i+6+1)//2)
require(5*c+3*205+6>2*10**12,"threshold")
require(c==406849938613 and (5*c+3*205+7)//2==1017124846843, "arithmetic")
