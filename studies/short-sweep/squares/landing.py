"""Specialize the verified window boundaries at the two historical joins."""
import sys
from sample import CASES, ROOT, sample

def group(name):
    n,T,d,_,_,m,offset,landing=CASES[name]
    _,_,blocks,trace=sample(name)
    is14=n==14
    W,H=(257,255)if is14 else (255,257)
    L,R,B,U=(-128,128,-127,127) if is14 else (-126,128,-128,128)
    J=5 if is14 else 4
    firstgap=4062 if is14 else 4038
    times=[]
    for idx,(a,size,_,_,_,_) in enumerate(blocks[:-1]):
        if idx%2:continue
        axis,g=((1,1),(0,1),(1,-1),(0,-1))[(idx//2)%4]
        at=max(range(a,a+size),key=lambda t:g*trace[t][axis])
        times.append(at)
    times.append(d)
    assert times[J]==m
    out=[]
    put=out.append
    put(f'''namespace {name}

def joinedBox (k : Nat) : Box :=
  ⟨{L}-2*(k:Int),{R}+2*(k:Int),{B}-2*(k:Int),{U}+2*(k:Int)⟩

theorem dimensions (k : Nat) :
    (joinedBox k).width={W}+4*k ∧ (joinedBox k).height={H}+4*k := by
  simp only [Box.width,Box.height,joinedBox]
  omega
''')
    for i,tag in [(J,'join'),(J+2,'next')]:
        t=f'{landing}+Certificate.ticks 16316 k'+('' if i==J else f'+({firstgap}+64*k)')
        put(f'''theorem {tag}_sides (k : Nat) :
    Extent (pathOf actual) ({t}) (rect{i}.widen (span 2 (k+{offset}))) ∧
    Extent (pathOf actual) ({t}-1) (rect{i-1}.widen (span 2 (k+{offset}))) := by
  have eq : {t} =
      {T}+(Certificate.ticks {d} (k+{offset})+({times[i]}+{32*i}*(k+{offset}))) := by
    unfold Certificate.ticks
    grind
  rw [eq]
  constructor
  · exact window{i} (k+{offset-1}) _
      (by simp only [Nat.add_assoc k {offset-1} 1,show {offset-1}+1={offset} by decide];omega)
      (by simp only [Nat.add_assoc k {offset-1} 1,show {offset-1}+1={offset} by decide];omega)
  · exact window{i-1} (k+{offset-1}) _
      (by simp only [Nat.add_assoc k {offset-1} 1,show {offset-1}+1={offset} by decide];omega)
      (by simp only [Nat.add_assoc k {offset-1} 1,show {offset-1}+1={offset} by decide];omega)

theorem {tag}_first {{q m : Nat}} (h : InsidePrefix (pathOf actual) q m)
    (k : Nat) (big : m≤k) :
    FirstSpan (pathOf actual) q ({t}) ({256+(i-J)//2}+4*(k:Int)) := by
  obtain ⟨here,before⟩:={tag}_sides k
  apply first_span h here before
  · simp only [Box.widen,rect{i-1},span]
    omega
  · simp only [Box.widen,rect{i},span]
    omega
''')
    put(f'''theorem exact_box (k : Nat) :
    Extent (pathOf actual) ({landing}+Certificate.ticks 16316 k) (joinedBox k) := by
  have eq : joinedBox k = rect{J}.widen (span 2 (k+{offset})) := by
    simp only [joinedBox,rect{J},Box.widen,span,Box.mk.injEq]
    omega
  rw [eq]
  exact (join_sides k).1

theorem aspect (t : Nat) (late : {T+d}≤t) :
    ∃ b,Extent (pathOf actual) t b ∧
      (b.{'width' if is14 else 'height'}=b.{'height' if is14 else 'width'}+1 ∨ b.{'width' if is14 else 'height'}=b.{'height' if is14 else 'width'}+2) := by
  obtain ⟨j,lo,hi⟩ := Certificate.ticks_index {d} (by decide) (t-{T})
  cases j with
  | zero =>
    simp [Certificate.ticks] at hi
    omega
  | succ k =>
    rw [Certificate.ticks_next (by decide : 128≤{d}) (k+1)] at hi''')
    for i in range(8):
        if i<7:
            put(f'    by_cases edge{i} : t<{T}+(Certificate.ticks {d} (k+1)+({times[i+1]}+{32*(i+1)}*(k+1)))')
        put(f'''    {'· ' if i<7 else ''}refine ⟨_,window{i} k t (by omega) (by omega),?_⟩
    {'  ' if i<7 else ''}simp only [Box.width,Box.height,Box.widen,rect{i},span]
    {'  ' if i<7 else ''}omega''')
    put(f'\nend {name}\n')
    return '\n'.join(out)

def main():
    header='''import Windows14
import Windows15
import Crossing

/-!
# Historical joins, all-time aspect and inequivalent blank tails

At the same two increasing long-side thresholds the two time gaps differ
by 24. Deleting prefixes and applying square-lattice isometries cannot
remove the discrepancy.
-/
namespace StripMotion
open StripGeometry

'''
    footer='''
theorem distinct_blank :
    ¬Similar (pathOf Short14.actual) (pathOf Short15.actual) := by
  intro e
  obtain ⟨q,p,tails⟩:=e.together
  obtain ⟨a,h⟩:=prefix_inside (pathOf Short14.actual) q
  obtain ⟨b,g⟩:=prefix_inside (pathOf Short15.actual) p
  let k:=a+b
  have left : a≤k := by unfold k;omega
  have right : b≤k := by unfold k;omega
  have := tails.same_offset (Short14.join_first h k left) (Short15.join_first g k right)
  have := tails.same_offset (Short14.next_first h k left) (Short15.next_first g k right)
  omega

end StripMotion
#print axioms StripMotion.Short14.exact_box
#print axioms StripMotion.Short15.exact_box
#print axioms StripMotion.Short14.aspect
#print axioms StripMotion.Short15.aspect
#print axioms StripMotion.distinct_blank
'''
    return header+'\n'.join(group(name) for name in CASES)+footer

if __name__=='__main__':
    target=ROOT/'Landings.lean'
    if '--check' in sys.argv:assert main()==target.read_text()
    else:target.write_text(main())
