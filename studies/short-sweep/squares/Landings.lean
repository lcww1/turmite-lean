import Windows14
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

namespace Short14

def joinedBox (k : Nat) : Box :=
  ⟨-128-2*(k:Int),128+2*(k:Int),-127-2*(k:Int),127+2*(k:Int)⟩

theorem dimensions (k : Nat) :
    (joinedBox k).width=257+4*k ∧ (joinedBox k).height=255+4*k := by
  simp only [Box.width,Box.height,joinedBox]
  omega

theorem join_sides (k : Nat) :
    Extent (pathOf actual) (512319+Certificate.ticks 16316 k) (rect5.widen (span 2 (k+58))) ∧
    Extent (pathOf actual) (512319+Certificate.ticks 16316 k-1) (rect4.widen (span 2 (k+58))) := by
  have eq : 512319+Certificate.ticks 16316 k =
      3232+(Certificate.ticks 1308 (k+58)+(775+160*(k+58))) := by
    unfold Certificate.ticks
    grind
  rw [eq]
  constructor
  · exact window5 (k+57) _
      (by simp only [Nat.add_assoc k 57 1,show 57+1=58 by decide];omega)
      (by simp only [Nat.add_assoc k 57 1,show 57+1=58 by decide];omega)
  · exact window4 (k+57) _
      (by simp only [Nat.add_assoc k 57 1,show 57+1=58 by decide];omega)
      (by simp only [Nat.add_assoc k 57 1,show 57+1=58 by decide];omega)

theorem join_first {q m : Nat} (h : InsidePrefix (pathOf actual) q m)
    (k : Nat) (big : m≤k) :
    FirstSpan (pathOf actual) q (512319+Certificate.ticks 16316 k) (256+4*(k:Int)) := by
  obtain ⟨here,before⟩:=join_sides k
  apply first_span h here before
  · simp only [Box.widen,rect4,span]
    omega
  · simp only [Box.widen,rect5,span]
    omega

theorem next_sides (k : Nat) :
    Extent (pathOf actual) (512319+Certificate.ticks 16316 k+(4062+64*k)) (rect7.widen (span 2 (k+58))) ∧
    Extent (pathOf actual) (512319+Certificate.ticks 16316 k+(4062+64*k)-1) (rect6.widen (span 2 (k+58))) := by
  have eq : 512319+Certificate.ticks 16316 k+(4062+64*k) =
      3232+(Certificate.ticks 1308 (k+58)+(1125+224*(k+58))) := by
    unfold Certificate.ticks
    grind
  rw [eq]
  constructor
  · exact window7 (k+57) _
      (by simp only [Nat.add_assoc k 57 1,show 57+1=58 by decide];omega)
      (by simp only [Nat.add_assoc k 57 1,show 57+1=58 by decide];omega)
  · exact window6 (k+57) _
      (by simp only [Nat.add_assoc k 57 1,show 57+1=58 by decide];omega)
      (by simp only [Nat.add_assoc k 57 1,show 57+1=58 by decide];omega)

theorem next_first {q m : Nat} (h : InsidePrefix (pathOf actual) q m)
    (k : Nat) (big : m≤k) :
    FirstSpan (pathOf actual) q (512319+Certificate.ticks 16316 k+(4062+64*k)) (257+4*(k:Int)) := by
  obtain ⟨here,before⟩:=next_sides k
  apply first_span h here before
  · simp only [Box.widen,rect6,span]
    omega
  · simp only [Box.widen,rect7,span]
    omega

theorem exact_box (k : Nat) :
    Extent (pathOf actual) (512319+Certificate.ticks 16316 k) (joinedBox k) := by
  have eq : joinedBox k = rect5.widen (span 2 (k+58)) := by
    simp only [joinedBox,rect5,Box.widen,span,Box.mk.injEq]
    omega
  rw [eq]
  exact (join_sides k).1

theorem aspect (t : Nat) (late : 4540≤t) :
    ∃ b,Extent (pathOf actual) t b ∧
      (b.width=b.height+1 ∨ b.width=b.height+2) := by
  obtain ⟨j,lo,hi⟩ := Certificate.ticks_index 1308 (by decide) (t-3232)
  cases j with
  | zero =>
    simp [Certificate.ticks] at hi
    omega
  | succ k =>
    rw [Certificate.ticks_next (by decide : 128≤1308) (k+1)] at hi
    by_cases edge0 : t<3232+(Certificate.ticks 1308 (k+1)+(145+32*(k+1)))
    · refine ⟨_,window0 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect0,span]
      omega
    by_cases edge1 : t<3232+(Certificate.ticks 1308 (k+1)+(286+64*(k+1)))
    · refine ⟨_,window1 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect1,span]
      omega
    by_cases edge2 : t<3232+(Certificate.ticks 1308 (k+1)+(459+96*(k+1)))
    · refine ⟨_,window2 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect2,span]
      omega
    by_cases edge3 : t<3232+(Certificate.ticks 1308 (k+1)+(602+128*(k+1)))
    · refine ⟨_,window3 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect3,span]
      omega
    by_cases edge4 : t<3232+(Certificate.ticks 1308 (k+1)+(775+160*(k+1)))
    · refine ⟨_,window4 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect4,span]
      omega
    by_cases edge5 : t<3232+(Certificate.ticks 1308 (k+1)+(956+192*(k+1)))
    · refine ⟨_,window5 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect5,span]
      omega
    by_cases edge6 : t<3232+(Certificate.ticks 1308 (k+1)+(1125+224*(k+1)))
    · refine ⟨_,window6 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect6,span]
      omega
    refine ⟨_,window7 k t (by omega) (by omega),?_⟩
    simp only [Box.width,Box.height,Box.widen,rect7,span]
    omega

end Short14

namespace Short15

def joinedBox (k : Nat) : Box :=
  ⟨-126-2*(k:Int),128+2*(k:Int),-128-2*(k:Int),128+2*(k:Int)⟩

theorem dimensions (k : Nat) :
    (joinedBox k).width=255+4*k ∧ (joinedBox k).height=257+4*k := by
  simp only [Box.width,Box.height,joinedBox]
  omega

theorem join_sides (k : Nat) :
    Extent (pathOf actual) (519304+Certificate.ticks 16316 k) (rect4.widen (span 2 (k+56))) ∧
    Extent (pathOf actual) (519304+Certificate.ticks 16316 k-1) (rect3.widen (span 2 (k+56))) := by
  have eq : 519304+Certificate.ticks 16316 k =
      13302+(Certificate.ticks 1852 (k+56)+(882+128*(k+56))) := by
    unfold Certificate.ticks
    grind
  rw [eq]
  constructor
  · exact window4 (k+55) _
      (by simp only [Nat.add_assoc k 55 1,show 55+1=56 by decide];omega)
      (by simp only [Nat.add_assoc k 55 1,show 55+1=56 by decide];omega)
  · exact window3 (k+55) _
      (by simp only [Nat.add_assoc k 55 1,show 55+1=56 by decide];omega)
      (by simp only [Nat.add_assoc k 55 1,show 55+1=56 by decide];omega)

theorem join_first {q m : Nat} (h : InsidePrefix (pathOf actual) q m)
    (k : Nat) (big : m≤k) :
    FirstSpan (pathOf actual) q (519304+Certificate.ticks 16316 k) (256+4*(k:Int)) := by
  obtain ⟨here,before⟩:=join_sides k
  apply first_span h here before
  · simp only [Box.widen,rect3,span]
    omega
  · simp only [Box.widen,rect4,span]
    omega

theorem next_sides (k : Nat) :
    Extent (pathOf actual) (519304+Certificate.ticks 16316 k+(4038+64*k)) (rect6.widen (span 2 (k+56))) ∧
    Extent (pathOf actual) (519304+Certificate.ticks 16316 k+(4038+64*k)-1) (rect5.widen (span 2 (k+56))) := by
  have eq : 519304+Certificate.ticks 16316 k+(4038+64*k) =
      13302+(Certificate.ticks 1852 (k+56)+(1336+192*(k+56))) := by
    unfold Certificate.ticks
    grind
  rw [eq]
  constructor
  · exact window6 (k+55) _
      (by simp only [Nat.add_assoc k 55 1,show 55+1=56 by decide];omega)
      (by simp only [Nat.add_assoc k 55 1,show 55+1=56 by decide];omega)
  · exact window5 (k+55) _
      (by simp only [Nat.add_assoc k 55 1,show 55+1=56 by decide];omega)
      (by simp only [Nat.add_assoc k 55 1,show 55+1=56 by decide];omega)

theorem next_first {q m : Nat} (h : InsidePrefix (pathOf actual) q m)
    (k : Nat) (big : m≤k) :
    FirstSpan (pathOf actual) q (519304+Certificate.ticks 16316 k+(4038+64*k)) (257+4*(k:Int)) := by
  obtain ⟨here,before⟩:=next_sides k
  apply first_span h here before
  · simp only [Box.widen,rect5,span]
    omega
  · simp only [Box.widen,rect6,span]
    omega

theorem exact_box (k : Nat) :
    Extent (pathOf actual) (519304+Certificate.ticks 16316 k) (joinedBox k) := by
  have eq : joinedBox k = rect4.widen (span 2 (k+56)) := by
    simp only [joinedBox,rect4,Box.widen,span,Box.mk.injEq]
    omega
  rw [eq]
  exact (join_sides k).1

theorem aspect (t : Nat) (late : 15154≤t) :
    ∃ b,Extent (pathOf actual) t b ∧
      (b.height=b.width+1 ∨ b.height=b.width+2) := by
  obtain ⟨j,lo,hi⟩ := Certificate.ticks_index 1852 (by decide) (t-13302)
  cases j with
  | zero =>
    simp [Certificate.ticks] at hi
    omega
  | succ k =>
    rw [Certificate.ticks_next (by decide : 128≤1852) (k+1)] at hi
    by_cases edge0 : t<13302+(Certificate.ticks 1852 (k+1)+(225+32*(k+1)))
    · refine ⟨_,window0 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect0,span]
      omega
    by_cases edge1 : t<13302+(Certificate.ticks 1852 (k+1)+(478+64*(k+1)))
    · refine ⟨_,window1 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect1,span]
      omega
    by_cases edge2 : t<13302+(Certificate.ticks 1852 (k+1)+(673+96*(k+1)))
    · refine ⟨_,window2 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect2,span]
      omega
    by_cases edge3 : t<13302+(Certificate.ticks 1852 (k+1)+(882+128*(k+1)))
    · refine ⟨_,window3 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect3,span]
      omega
    by_cases edge4 : t<13302+(Certificate.ticks 1852 (k+1)+(1107+160*(k+1)))
    · refine ⟨_,window4 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect4,span]
      omega
    by_cases edge5 : t<13302+(Certificate.ticks 1852 (k+1)+(1336+192*(k+1)))
    · refine ⟨_,window5 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect5,span]
      omega
    by_cases edge6 : t<13302+(Certificate.ticks 1852 (k+1)+(1587+224*(k+1)))
    · refine ⟨_,window6 k t (by omega) (by omega),?_⟩
      simp only [Box.width,Box.height,Box.widen,rect6,span]
      omega
    refine ⟨_,window7 k t (by omega) (by omega),?_⟩
    simp only [Box.width,Box.height,Box.widen,rect7,span]
    omega

end Short15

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
