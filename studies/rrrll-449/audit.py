#!/usr/bin/env python3
"""Optional, independent inspection of the supplied row data. No Lean dependencies."""
import re
from pathlib import Path
from collections import Counter

def require(condition, message):
    if not condition:
        raise ValueError(message)

rows = []
for b, chunk in re.findall(r'def t(\d+) : List Row := rowData "([^"]+)"',
                          Path(__file__).with_name("Compact.lean").read_text()):
    require(16*int(b) == len(rows), "nonconsecutive block")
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
            c2, ss, rr, _ = rows[child]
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
        budget -= 13
    require(cursor == len(links), (index,"unused links"))

for index, cap, sh, kind in [(213,135,0,0),(399,122,1,2),(398,122,1,1)]:
    c,s,r,_ = rows[index]
    outside = [(-1,-1),(-1,1),(-2,0),(-2,2)] if sh == 0 else [(-1,1),(1,1),(0,2),(2,2)]
    require(c <= cap and s == ({(0,1):kind} if kind else {}) and r == dict.fromkeys(outside,5),
            (index,"opening"))

require(min(r[0] for r in rows) >= 56, "row reserve")
print("minimum row budget =",min(r[0] for r in rows))
a = 0
for i in range(1,450):
    a = max(0,(65*a+93*i-175+61)//62)
print(len(rows), "rows")
print(sum(len(s)+len(r) for _,s,r,_ in rows), "facts")
for label, number in stats.items():
    print(number,label)
print("lower bound for displacement 450 =", a)
require(a > 10**12,"threshold")
