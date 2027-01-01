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
                              Path(__file__).with_name(f"Roster{i}.lean").read_text() for i in range(11))):
    require(16*int(b) == (len(rows) if len(rows)<33628 else len(rows)-33628), "nonconsecutive block")
    for record in chunk.split(";"):
        a, b = record.split(":")
        budget, *words = map(int, a.split())
        sites, rooms = {}, {}
        for word in words:
            x, y, v = word//512-32, word//8%64-32, word%8
            require(1 <= v <= 5 and max(abs(x),abs(y)) <= 29, "bad fact")
            dest = sites if v < 4 else rooms
            require((x,y) not in dest, "duplicate mark")
            dest[x,y] = v
        rows.append((budget, sites, rooms, list(map(int,b.split()))))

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
for index, (budget, known, rooms, links) in enumerate(rows):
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
            c2, ss, rr, _ = rows[child if child<1000000 else child-1000000+33628]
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


    if rows[index][0] < 90:
        require(known.get((0,1)) in (1,3) or any(known.get(p)==2 for p in corners[:3]) or
                any(rooms.get((2*x-1,2*y-1))==5 for x,y in corners), (index,"reserve"))
for j in range(4):
    c,s,r,_=rows[33628+j]
    require(c<=97 and s=={(0,1):2+j//2} and all(v==5 and (x<0 if j%2==0 else y>0) for (x,y),v in r.items()), "gate")
print("rows",len(rows))
print("facts",sum(len(s)+len(r) for _,s,r,_ in rows))
print(stats)
c=1
for i in range(2,276):
    e=max(1,(3*c+39*(i-1)+138+73)//74)
    c+=2*e-1
    if i>=274:
        print("height",i,"switches",c,"moves",(5*c+3*i+6+1)//2)
require(5*c+3*275+6>2*10**12,"threshold")
