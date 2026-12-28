import Payment
/-! No double spending between different faces at the same cut. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window
open scoped Classical
variable {d t : ℕ} {g l : Frame}

def ClearGap (d t : ℕ) (g : Frame) : Prop := ∃ i j, Gap d t g i j

noncomputable def slots (d t : ℕ) :=
  (Finset.range t).filter (fun u => ringAt u = d+1 ∧ switch u)
noncomputable def claim (d t : ℕ) (g : Frame) :=
  (slots d t).filter (fun u => ∃ i j, Gap d t g i j ∧ i+1 < u ∧ u < j)

theorem totalSlots (d t : ℕ) : (slots d t).card = crossesRing d t := by
  rw [Finset.card_eq_sum_card_fiberwise (f := point) (t := rim d)]
  · unfold crossesRing
    apply Finset.sum_congr rfl
    intro p hp
    have v := (rim_iff _ _).mp hp
    unfold slots Window.turnsOf
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro i _
    change (ringAt i = d+1 ∧ switch i) ∧ point i = p ↔ point i = p ∧ switch i
    unfold ringAt
    grind
  · intro i h
    exact (rim_iff _ _).mpr (Finset.mem_filter.mp h).2.1

theorem claim_two (h : ClearGap d t g) : 2 ≤ (claim d t g).card := by
  obtain ⟨i,j,a⟩ := h
  obtain ⟨x,y,xl,m,yr,b,c,e,f⟩ := a.collect
  have fin := a.done
  have one : x ∈ claim d t g := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),b,c⟩,i,j,a,xl,by omega⟩
  have two : y ∈ claim d t g := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),e,f⟩,i,j,a,by omega,yr⟩
  exact Finset.one_lt_card.mpr ⟨x,one,y,two,m.ne⟩

theorem same {k : ℕ} (x : k ∈ claim d t g) (y : k ∈ claim d t l)
    (ag : Aligned g) (al : Aligned l) : g = l := by
  obtain ⟨i,j,a,ix,xj⟩ := (Finset.mem_filter.mp x).2
  obtain ⟨u,v,b,ux,xv⟩ := (Finset.mem_filter.mp y).2
  rcases lt_trichotomy i u with e|rfl|e
  · have := a.quiet (u+1) (by omega) (by omega) b.first.switchB
    have := b.exit;omega
  · exact faithful ag al (a.first.onB.1.symm.trans b.first.onB.1)
  · have := b.quiet (i+1) (by omega) (by omega) a.first.switchB
    have := a.exit;omega

noncomputable def paidFaces (d t : ℕ) :=
    (faces (d+1) t).filter (fun g => Shape g t ∧ ClearGap d t g)
theorem twice (d t : ℕ) : 2 * (paidFaces d t).card ≤ crossesRing d t := by
  let F := paidFaces d t
  have dis : (↑F : Set Frame).PairwiseDisjoint (claim d t) := by
    intro g hg l hl ne
    apply Finset.disjoint_left.mpr
    intro i a b
    exact ne (same a b (aligned_at (Finset.mem_filter.mp hg).1).1
                       (aligned_at (Finset.mem_filter.mp hl).1).1)
  calc
    _ = ∑ _ ∈ F, 2 := by simp [F,Nat.mul_comm]
    _ ≤ ∑ g ∈ F, (claim d t g).card := Finset.sum_le_sum fun _ m =>
      claim_two (Finset.mem_filter.mp m).2.2
    _ = (F.biUnion (claim d t)).card := (Finset.card_biUnion dis).symm
    _ ≤ (slots d t).card := by
      apply Finset.card_le_card
      intro i a
      obtain ⟨g,_,b⟩ := Finset.mem_biUnion.mp a
      exact (Finset.mem_filter.mp b).1
    _ = _ := totalSlots d t

noncomputable def remaining (d t : ℕ) := visible (d+1) t - (paidFaces d t).card
theorem residual (d t : ℕ) :
    snapshot (d+1) t ≤ 2*(crossesRing d t : ℤ)+4*(remaining d t : ℤ) := by
  have := twice d t
  have := from_board (d+1) t
  unfold remaining
  omega
end TurmiteLean.Highways.PhaseOne.Returns
