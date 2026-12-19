"""Propose intermediates from the C++ trace and check every move in Lean."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess, sys, os
def chain(names):
    if len(names)==1:
        return names[0]
    middle=len(names)//2
    return "(join "+chain(names[:middle])+" "+chain(names[middle:])+")"
ns="TurmiteLean.Highways.GrowingStrips.West"
hdr=f"namespace {ns}\nset_option maxRecDepth 131072\nset_option maxHeartbeats 30000000\nset_option Elab.async false\n"
data=[line.split() for line in Path("state.log").read_text().splitlines()]
assert data[0]==["0","57740","0","0"] and data[-1][:3]==["6572617","4450","3"]
names=[]
for j in range(0,len(data)-1,20):
    mod=f"G{j//20:03}"
    names.append(mod)
    s="import Move\n"+hdr+"namespace "+mod+"\n"
    proofs=[]
    for k,(clock,pos,d,hexdata) in enumerate(data[j:j+21]):
        s+=f'def p{k} : Checkpoint := ⟨{pos},{d},packed% "{hexdata}"⟩\n'
        if k:
            s+=f'theorem m{k} : Moves {int(clock)-t} p{k-1} p{k} := checked (by decide +kernel)\n'
            proofs.append(f"m{k}")
        t=int(clock)
    s+=f"theorem run : Moves {t-int(data[j][0])} p0 p{k} := by\n  have result := "+chain(proofs)+"\n  exact result\n"
    Path(mod+".lean").write_text(s+"end "+mod+"\nend "+ns+"\n")
Path("Dispatch.lean").write_text("".join("import "+m+"\n" for m in names)+hdr+
    f"def last := {names[-1]}.p{k}\ntheorem route : Moves 6572617 ⟨57740,0,0⟩ last := by\n  have result := "+
    chain([m+".run" for m in names])+"\n  exact result\n#print axioms route\nend "+ns+"\n")
def build(mod):
    target=Path(".lake/build/lib/lean")/(mod+".olean")
    result=subprocess.run(["lean","-j1","-o",target,mod+".lean"],capture_output=True,text=True)
    if result.returncode:
        print(mod,result.stdout[:800],result.stderr[:500],flush=True)
        raise SystemExit(result.returncode)
    print("checked",mod,flush=True)
with ThreadPoolExecutor(int(sys.argv[1])) as pool:
    list(pool.map(build,names[slice(*(map(int,sys.argv[2:]) if len(sys.argv)>2 else [None]))]))
if len(sys.argv)==2:
    build("Dispatch")
