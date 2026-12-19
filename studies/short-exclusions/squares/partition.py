"""Split the longest square entrance into independent kernel jobs."""
from pathlib import Path
s=Path("C.lean").read_text()
prefix,steps=s.split("theorem move0",1)
steps="theorem move0"+steps
steps,end=steps.split("theorem entrance",1)
name="StripMotion.LRRRLLLR"
Path("CStates.lean").write_text(prefix+"end "+name+"\n")
hdr="namespace "+name+"\nopen StripGeometry\nset_option maxRecDepth 65536\nset_option maxHeartbeats 30000000\nset_option Elab.async false\n"
items=steps.split("theorem move")[1:]
modules=[]
for l in range(0,len(items),22):
 mod=f"CStep{l//22:02}"
 modules.append(mod)
 Path(mod+".lean").write_text("import CStates\n"+hdr+"".join("theorem move"+text for text in items[l:l+22])+"end "+name+"\n")
Path("C.lean").write_text("".join(f"import {x}\n" for x in modules)+hdr+"theorem entrance"+end)
path=Path("lakefile.toml")
toml=path.read_text()
if '"CStates"' not in toml:
 path.write_text(toml.replace('"C",','"CStates",'+''.join(f'"{m}",' for m in modules)+'"C",'))
# Building large decimal or hex numeral syntax one digit at a time is costly.
# Use a balanced elaborator. These are untrusted proposals for kernel reduction.
import re
for name in ("CStates.lean","C.lean"):
 p=Path(name)
 p.write_text('import PackedHex\n'+re.sub(r'0x([0-9a-f]+)',r'packed% "\1"',p.read_text()))
# Split the slowest reduction into eight 128-step kernel checks.
from pathlib import Path
import re
def split(k):
    z=Path("CStates.lean").read_text().split(f'def p{k} : Packed := ')[1].splitlines()[0]
    x,y,u,v,code=re.match(r'⟨⟨\((-?\d+),(-?\d+)\),\((-?\d+),(-?\d+)\)⟩,packed% "(\w+)"⟩',z).groups()
    x,y,u,v=map(int,(x,y,u,v))
    a=int(code,16)
    path=Path(f"CStep{k//22:02}.lean")
    out='';prev=f'p{k}';L=[]
    for j in range(1,9):
        for i in range(128):
            off=8*(x+66+133*(y+67))
            sym=(a>>off)%8
            u,v=(v,-u) if sym in (1,2,3,7) else (-v,u)
            a+=1<<off;x+=u;y+=v
        cur=f'p{k}a{j}' if j<8 else f'p{k+1}'
        if j<8:out+=f'def {cur} : Packed := ⟨⟨({x},{y}),({u},{v})⟩,packed% "{a:x}"⟩\n'
        name=f"sub{k}a{j}"
        out+=f'theorem {name} : run (raw word.cyclic) (Packed.inflate frame {prev}) 128 = Packed.inflate frame {cur} :=\n  from_packed (by decide +kernel)\n'
        L.append(name);prev=cur
    while len(L)>1:L=[f"(chain {a} {b})" for a,b in zip(L[::2],L[1::2])]
    start,rest=path.read_text().split(f'theorem move{k} :')
    statement,rest=rest.split('  from_packed (by decide +kernel)\n',1)
    path.write_text(start+out+f'theorem move{k} :'+statement+'  by\n    have proof := '+L[0]+'\n    exact proof\n'+rest)
split(308)
