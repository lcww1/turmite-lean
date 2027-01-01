"""Split the kernel reduction into disjoint intervals. No search results as input."""
from pathlib import Path

def combine(lo,n,step,name):
    if n==1:return f"{name}{lo}"
    a=n//2
    return (f"(merge (lo := {lo*step}) (a := {a*step}) (b := {(n-a)*step}) "
            f"{combine(lo,a,step,name)} {combine(lo+a,n-a,step,name)})")

for j in range(25):
    s="import Block\nnamespace Parity\nset_option maxHeartbeats 40000000\nset_option maxRecDepth 65536\n"
    for i in range(25*j,25*j+25):
        s+=f"private theorem cell{i} : Segment {125*i} 125 := segment (by decide +kernel)\n"
    s+=f"theorem part{j} : Segment {j*3125} 3125 :=\n  {combine(j*25,25,125,'cell')}\nend Parity\n"
    Path(f"Part{j}.lean").write_text(s)
s="".join(f"import Part{j}\n" for j in range(25))
s+="namespace Parity\ntheorem verified : Segment 0 78125 :=\n  "+combine(0,25,3125,"part")+"\nend Parity\n"
Path("Verified.lean").write_text(s)
