import TurmiteLean.Highways.SingleRight.AffineSound
import TurmiteLean.Highways.SingleRight.Observe

/-! Closing the infinite front. At this orientation, local x > 251 is
strictly west of column zero, so those cells have their initial distance. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Affine

open Compression

def sample (z : Grid) (k : Nat) : Bool :=
  let s := (board 736 z tailClock).state (688+k) k
  let target := seed (tailSplit k)
  decide (s.cell = tailFrame.place target.cell ∧ s.heading = tailFrame.dir target.heading) &&
    (strip 251).all (fun p =>
      decide (Front p → s.symbols (tailFrame.place p) = target.symbols p))

theorem sampled {z : Grid} {k : Nat} (h : sample z k = true) :
    AtEnd (board 736 z tailClock) k := by
  simp only [sample,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro p hp
  by_cases mem : p ∈ strip 251
  · exact h.2 p mem hp
  have b : band p := by unfold band; unfold Front at hp; omega
  have gt : ¬p.1 ≤ 251 := fun le => mem (inside_strip b le)
  have outside : (tailFrame.place p).1 + ((736 : Nat) : Int) + 1 < 0 := by
    simp only [tailFrame,Frame.place]; omega
  have absent : p ∉ patch := by
    have short : ∀ x ∈ patch, x.1 ≤ 5 := by decide
    intro ha
    have := short _ ha
    omega
  rw [(legal (tailSplit k)).2 _ absent]
  change colour (688+k) ((field 736 z (tailFrame.place p)).atK k) = 0
  have e : field 736 z (tailFrame.place p) = lengthLine := by
    simp only [field,dist,outside,↓reduceIte]
    rfl
  rw [e]
  simp [lengthLine,Line.atK,colour]

def accept (s : Snapshot) : Bool :=
  let w := stop s
  w.safe && s.grid.ok &&
  decide (w.grid.clock = tailClock.atK 2048 ∧ w.slope = tailClock.slope) &&
  sample w.grid 0 && sample w.grid 1

/-- This implication leaves only the complete grid equality and a
closed final test to reduce. It supplies the earlier TailCertificate. -/
theorem confirm {s : Snapshot} (cert : many 68214400 (origin 736) = s)
    (endTest : accept s = true) : TailCertificate := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at endTest
  obtain ⟨⟨⟨⟨safe,ok⟩,clock,slope⟩,h₀⟩,h₁⟩ := endTest
  obtain ⟨t,ht,hs,r⟩ := replay cert safe ok
  have eq : t = tailClock := by
    rw [clock] at ht
    rw [slope] at hs
    cases t
    simp only [Line.atK,tailClock,Line.mk.injEq] at ht hs ⊢
    omega
  subst t
  exact ⟨_,r,rfl,sampled h₀,sampled h₁⟩

end TurmiteLean.Highways.SingleRight.KernelMachine.Affine
