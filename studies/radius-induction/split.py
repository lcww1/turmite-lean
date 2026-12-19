"""Partition the radius-three calculation. All cuts and glue are checked by Lean."""
from pathlib import Path

LIMIT = 24
HEADER = """namespace TurmiteLean.Highways.Radius
open Short
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
set_option Elab.async false
"""
FOOTER = "end TurmiteLean.Highways.Radius\n"


def choices(x, y, past):
    stale = False
    for i, j, c in past:
        if (i, j) == (x, y):
            return [] if c and stale else [c]
        if max(abs(x-i),abs(y-j)) > 3:
            stale = True
    return [0] if stale or x >= 3 or abs(y) > 3 else [0,1,2]


def build(x=0, y=0, d=1, past=()):
    children = []
    if x >= 0:
        for c in choices(x,y,past):
            u = (d + (1 if c == 1 else -1)) % 4
            children.append((c, build(x+(0,1,0,-1)[u],y+(1,0,-1,0)[u],u,
                                     ((x,y,(c+1)%3),)+past)))
    leaves = sum(v[0] for _,v in children) or 1
    return leaves, (x,y,d,past), children


def statement(state):
    x,y,d,past = state
    k = 160-len(past)
    assert k > 0
    direction = ("north","east","south","west")[d]
    entries = ",".join(f"(({i},{j}),{c})" for i,j,c in past)
    return k, f"({x}) ({y}) .{direction} [{entries}]"


pieces, joins = [], []


def certify(tree):
    n, state, children = tree
    k,args = statement(state)
    if n <= LIMIT:
        name = f"cut{len(pieces):04d}"
        pieces.append(f"theorem {name} : Node {k} {args} := by decide +kernel\n")
        return name
    refs = " ".join(certify(child) for _,child in children)
    name = f"join{len(joins):04d}"
    prove = "three" if len(children)==3 else "one"
    c = "" if prove=="three" else " "+str(children[0][0])
    joins.append(f"theorem {name} : Node {k} {args} :=\n"
                 f"  {prove} {k-1} {args}{c} (by decide +kernel) {refs}\n")
    return name


root = certify(build())
group = 12
parts = []
for i in range(0,len(pieces),group):
    name = f"Part{i//group:03d}"
    Path(name+".lean").write_text("import Split\n"+HEADER+"\n".join(pieces[i:i+group])+FOOTER)
    parts.append(name)
imports = "".join("import "+part+"\n" for part in parts)
result = f"theorem LRL_three : Barrier LRL 3 := checked (fuel:=160) {root}\n#print axioms LRL_three\n"
Path("Three.lean").write_text(imports+HEADER+"\n".join(joins)+"\n"+result+FOOTER)
print(len(parts),"modules,",len(pieces),"kernel checks,",len(joins),"joins")
