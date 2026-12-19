"""Construct Lean witnesses. The kernel verifies every proposed move and dependency."""
from pathlib import Path
from cuts import par,find
from replay import VECTORS
import sys

def truth(x):return str(x).lower()
def natural(n):return hex(n)
def pair(x,y):return f"⟨{truth(x)},{truth(y)}⟩"
def generate(letter,index,h,chunk=640):
 w,_,r=par[index]
 w,t,z,f,box,J,cuts,m,r,P,parts=find(w,h,r)
 L,R,B,T=box
 W,H=R-L+1,T-B+1
 jl,jr,jb,jt=J
 u,d,e,b=cuts
 def slot(x,y):
  assert L<=x<=R and B<=y<=T
  return (y-B)*W+x-L
 mask=sum(1<<slot(*p) for p in P)
 rule=' || '.join(f'(n == {i})' for i,v in enumerate(w) if v=='R')
 lines=[];put=lines.append
 base=f"""import Pumping
/- Generated reference walk and proof for {w}. West and south indices are negative. -/
namespace StripMotion.{w}
open StripGeometry
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
set_option Elab.async false
def word : Word := ⟨8, by decide, fun n => {rule}⟩
def frame : Panel := ⟨{L},{B},{W},{H}⟩"""
 put(base)
 code=0;x=y=dr=0
 def state(x,y,dr,code):
  u,v=VECTORS[dr]
  return f"⟨⟨({x},{y}),({u},{v})⟩,{natural(code)}⟩"
 chunks=[]
 for j,i in enumerate(range(0,t,chunk)):
  n=min(t-i,chunk)
  start=state(x,y,dr,code)
  for _ in range(n):
   off=8*slot(x,y);a=(code>>off)&255
   assert a<255
   dr=(dr+(1 if w[a%8]=='R' else 3))%4
   code+=1<<off
   x+=VECTORS[dr][0];y+=VECTORS[dr][1]
  chunks.append((start,n))
 assert (x,y,dr)==z[0][:3] and code==sum(n<<(8*slot(*p)) for p,n in f.items())
 for i,(start,n) in enumerate(chunks):put(f"def p{i} : Packed := {start}")
 put(f"def s0 : Packed := {state(x,y,dr,code)}")
 for i,(_,n) in enumerate(chunks):
  end=f'p{i+1}' if i+1<len(chunks) else 's0'
  put(f"""theorem move{i} : run (raw word.cyclic) (Packed.inflate frame p{i}) {n} = Packed.inflate frame {end} :=
  from_packed (by decide +kernel)""")
 def assemble(l,k):
  if k==l+1:return 'move'+str(l)
  mid=(l+k)//2
  return f"(chain {assemble(l,mid)} {assemble(mid,k)})"
 put(f"""theorem entrance : run (raw word.cyclic) blank {t} = Packed.inflate frame s0 := by
  have joined := {assemble(0,len(chunks))}
  have init : Packed.inflate frame p0 = blank := zero_panel frame
  rw [init] at joined
  exact joined

def plan : Plan where
  step := {r}
  pos := by decide
  left := {jl}
  right := {jr}
  low := {jb}
  high := {jt}
  across := fun y => if y>{jt} then {u} else {d}
  along := fun x => if x>{jr} then {e} else {b}
  across_inner := by intro y; split <;> decide
  along_inner := by intro x; split <;> decide
  north := by intros; split <;> (try split) <;> omega
  south := by intros; split <;> (try split) <;> omega
  east := by intros; split <;> (try split) <;> omega
  west := by intros; split <;> (try split) <;> omega

def band : Band where
  plan := plan
  frame := frame
  margin := {m}
  positive := by decide
  mask := fun p => decide (({hex(mask)} >>> frame.slot p)%2=1)
  v := word.cyclic
  high := 254
  low := by decide
""")
 durations=[];terms=[];inc=0
 for i,(lo,hi,(kind,a,c)) in enumerate(parts):
  for X,Y,di,val in z[lo:hi]:
   off=8*slot(X,Y)
   assert ((code>>off)&255)==val<255
   code+=1<<off
  x,y,dr=z[hi][:3]
  put(f'def s{i+1} : Packed := {state(x,y,dr,code)}')
  sec={"f":f".fixed {pair(a,c)}","h":f".horizontal {truth(a)} {truth(c)}","v":f".vertical {truth(a)} {truth(c)}"}[kind]
  put(f"theorem seg{i} : band.segment ({sec}) s{i} s{i+1} {hi-lo}=true := by decide +kernel")
  terms.append(f'(band.checked (fun _ _ => rfl) seg{i})')
  durations.append(dict(f='',h='(a+1)*',v='(b+1)*')[kind]+str(hi-lo))
  if kind!='f':inc+=hi-lo
 N=len(parts)
 term=terms[0]
 for s in terms[1:]:term=f'(Checked.seq {term} {s})'
 corner=pair(*parts[0][2][1:])
 put(f"""def duration : Duration := fun a b => {' + '.join(durations)}

theorem checked : Checked plan band.P (raw word.cyclic) {corner} (Packed.inflate frame s0)
    {corner} (Packed.inflate frame s{N}) duration :=
  {term}""")
 refs=[]
 for i in range(0,H,4):
  j=min(i+4,H)
  put(f"theorem row{i} : band.rowTest s0 s{N} {i} {j}=true := by decide +kernel")
  refs.append(f"(band.verifyRows s0 s{N} {i} {j} row{i})")
 ref=refs.pop()
 while refs: ref=f"(Band.Rows.append {refs.pop()} {ref})"
 y=z[0][1];a=len(z)-1-inc//2;b=inc//2
 put(f"""theorem closed : band.closes s0 s{N}=true := band.allRows s0 s{N} {ref}

def witness : Certificate plan (raw word.cyclic) where
  P := band.P
  margin := band.margin
  nonnegative := band.positive
  outside := fun _ hz => (band.bounded hz).2.1
  inside := fun _ hz => (band.bounded hz).2.2
  blank := 0
  entrance := Packed.inflate frame s0
  exit := Packed.inflate frame s{N}
  corner := {corner}
  duration := duration
  positive := by decide
  checked := checked
  pose := by decide +kernel
  closure := fun _ hz _ h => (band.passed closed hz h).1
  compare := fun _ hz _ h => (band.passed closed hz h).2

theorem sample (j : Nat) :
    (location word ({t}+j*({a}+{b}*j))).2 = {y}+{r}*(j:Int) := by
  apply northLaw witness {t} {a} {b} entrance rfl
  · intro p h
    change plan.Exterior {m} p at h
    change frame.decode s0.code p=0
    have out : ¬frame.Inside p := by
      simp only [Plan.Exterior,plan] at h
      simp only [frame,Panel.Inside]
      omega
    simp only [Panel.decode,ite_eq_right out]
  · intro n
    change duration n n=_
    unfold duration
    omega

theorem no_highway : ¬Highway word :=
  noHighway {t} {a} {b} {y} {r} (by decide) (by decide) (by decide) sample
end StripMotion.{w}
#print axioms StripMotion.{w}.no_highway
""")
 Path(letter+".lean").write_text("\n".join(lines))
if __name__=='__main__':
 for i,(letter,h) in enumerate(zip('ABC',[15,17,69])):
  if len(sys.argv)<2 or letter in sys.argv[1]:generate(letter,i,h,1024 if i==2 else 640)
