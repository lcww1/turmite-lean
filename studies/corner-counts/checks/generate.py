"""Untrusted source generator. Every proposed checkpoint is proved in Lean."""
from pathlib import Path

def generate(path,name,word,limit,chunk=320):
    def point():
        return f"⟨({x},{y}),.{['north','east','south','west'][h]},0x{bits:x},{i},{j},0x{mask:x},true⟩"
    n=len(word)
    x=y=h=i=j=bits=mask=prev=0
    lines=["import Corner.History", "namespace TurmiteLean.EvenDilation.Corner", 
           "open TurmiteLean.Highways", "set_option maxHeartbeats 8000000",
           "set_option maxRecDepth 8000", ""]
    if name=="short":
        lines.append("def short : Word := ⟨[.right,.left],by decide⟩")
    lines.extend([f"namespace {name.capitalize()}Run", "def p0 : Tape := zero",
                  f"theorem run0 : march {name} zero 0 = p0 := rfl"])
    for t in range(1,limit+1):
        assert -16<=x<16 and -16<=y<16
        shift=3*((x+16)+32*(y+16))
        old=(bits>>shift)%8
        bits^=(old ^ ((old+1)%n))<<shift
        h=(h+(1 if word[old]=='R' else -1))%4
        x+=(0,1,0,-1)[h]; y+=(1,0,-1,0)[h]
        if x==y==h==0:
            u=(bits>>(3*(16+32*16)))%8
            v=(bits>>(3*(17+32*16)))%8
            key=((i*8+j)*4+(u+n-i)%n)*4+(v+n-j)%n
            mask|=1<<key
            i,j=u,v
        if t%chunk==0 or t==limit:
            lines.extend(["",f"def p{t} : Tape := {point()}",
              f"theorem block{t} : march {name} p{prev} {t-prev} = p{t} := by decide +kernel",
              f"theorem run{t} : march {name} zero {t} = p{t} := by",
              f"  change march {name} zero ({prev}+{t-prev}) = p{t}",
              f"  rw [appendMarch,run{prev},block{t}]"])
            prev=t
    lines+=["",f"end {name.capitalize()}Run","end TurmiteLean.EvenDilation.Corner",""]
    path.write_text("\n".join(lines))

if __name__=="__main__":
    generate(Path('Corner/SeedRun.lean'), 'seed', 'RRRRLL', 14840)
    generate(Path('Corner/ShortRun.lean'),'short','RRLL',14512)

