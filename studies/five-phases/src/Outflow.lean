import Energy
/-!
Charge every interval outside a chosen face layer at once. Josh Miller's
local window proof and site clock give a statement about the net change
of an actual finite set of sites, including in a nonzero background.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.Uniform
open Ant hiding norm outside
open Window Debit
open PhaseOne (outside)
variable (p : Fin 5)

/-- Exterior of the d-th face layer. -/
def beyond (d : ℕ) := outside (d+1)

theorem beyond_fine (s d : ℕ) [DecidablePred (· ∈ beyond d)] :
    Fine (fun f => decide (f ∈ beyond d)) (viewOf (walk (world p) s)) := by
  classical
  have a := away_fine p s
  refine ⟨a.1, fun f e m => a.2 f e ?_⟩
  have b := of_decide_eq_true m
  change d+1 ≤ Ant.norm f at b
  apply decide_eq_true
  change f ≠ (0,0)
  rintro rfl
  simp [Ant.norm] at b

noncomputable def edgeSet (w : World) (d n : ℕ) : Finset P := by
  classical
  exact (sitesRead w n).filter (Touches (beyond d))
noncomputable def mass (w : World) (z : Finset P) := ∑ x ∈ z, weight (w.v x)
noncomputable def bills (w : World) (d n : ℕ) :=
  ∑ x ∈ edgeSet w d n, turnsOf w n x
noncomputable def totalReads (w : World) (d n : ℕ) :=
  ∑ x ∈ edgeSet w d n, readsOf w n x
noncomputable def extTime (w : World) (d n : ℕ) := windowTime (beyond d) w n

/-- Count reads of exterior-incident sites made from outside the exterior.
They provide the only opportunities for replenishment from within. -/
noncomputable def feed (w : World) (d n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun t =>
    Touches (beyond d) (walk w t).p ∧ faceOf (walk w t) ∉ beyond d).card

open scoped Classical in
theorem count_reads (w : World) (d n : ℕ) :
    totalReads w d n = ((Finset.range n).filter fun t =>
      Touches (beyond d) (walk w t).p).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (walk w t).p) (t := edgeSet w d n)]
  · unfold totalReads
    apply Finset.sum_congr rfl
    intro x hx
    have v := (Finset.mem_filter.mp hx).2
    unfold readsOf
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro t _
    grind
  · intro t ht
    have ht := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht.1, ht.2⟩

theorem split_reads {w : World} (posew : PoseOK w) (d n : ℕ) :
    totalReads w d n = extTime w d n + feed w d n := by
  classical
  rw [count_reads]
  unfold extTime windowTime feed
  rw [← Finset.card_union_of_disjoint]
  · apply congrArg Finset.card
    ext t
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨h,u⟩
      by_cases b : faceOf (walk w t) ∈ beyond d
      · exact Or.inl ⟨h,b⟩
      · exact Or.inr ⟨h,u,b⟩
    · rintro (⟨h,b⟩ | ⟨h,u,_⟩)
      · refine ⟨h,?_⟩
        rcases face_ends (pose_walk posew t) with e | e <;> rw [e] at b
        · exact Or.inl b
        · exact Or.inr b
      · exact ⟨h,u⟩
  · rw [Finset.disjoint_left]
    exact fun _ h k => (Finset.mem_filter.mp k).2.2 (Finset.mem_filter.mp h).2

theorem feed_le {w : World} (posew : PoseOK w) (d n : ℕ) :
    feed w d n ≤ windowTime (band d 0) w n := by
  classical
  unfold feed windowTime
  apply Finset.card_le_card
  apply Finset.monotone_filter_right
  intro t _ ht
  obtain ⟨u,v⟩ := ht
  have k : faceOf (walk w t) ∈ expand (outside (d+1)) := by
    have r := ends_neighbour (walk w t).p
    rcases face_ends (pose_walk posew t) with e | e <;> rw [e] <;> rcases u with a | a
    · exact .inl a
    · exact .inr ⟨_, a, r.symm⟩
    · exact .inr ⟨_, a, r⟩
    · exact .inl a
  have b := expand_far d k
  change ¬ d+1 ≤ Ant.norm (faceOf (walk w t)) at v
  exact ⟨b,by omega⟩

theorem net_clock (w : World) (d n : ℕ) :
    5 * bills w d n + mass (walk w n) (edgeSet w d n) =
      2 * totalReads w d n + mass w (edgeSet w d n) := by
  unfold bills mass totalReads
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => site_clock w n x

theorem local_cost (s d n : ℕ) :
    let w := walk (world p) s
    20 * extTime w d n ≤ 49 * bills w d n + 140 := by
  classical
  let w := walk (world p) s
  have b := local_window w n (pose_walk (pose p) s) _ (beyond_fine p s d)
  rw [← time_card, cost_card] at b
  have eq : bills w d n = ((Finset.range n).filter fun t =>
      Touches (beyond d) (walk w t).p ∧ 3 ≤ phase (walk w t)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (walk w t).p)
      (t := edgeSet w d n)]
    · unfold bills
      apply Finset.sum_congr rfl
      intro x hx
      have v := (Finset.mem_filter.mp hx).2
      unfold turnsOf
      rw [Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro t _
      grind
    · intro t ht
      have ht := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht.1, ht.2.1⟩
  rw [← eq] at b
  exact b

/-- A single additive constant irrespective of the number of trips. -/
theorem rolling_cut (s d n : ℕ) :
    let w := walk (world p) s
    let z := edgeSet w d n
    2 * extTime w d n + 49 * mass (walk w n) z ≤
      98 * feed w d n + 49 * mass w z + 700 := by
  have a := local_cost p s d n
  have b := net_clock (walk (world p) s) d n
  have c := split_reads (pose_walk (pose p) s) d n
  dsimp only at a ⊢
  omega

end TurmiteLean.Highways.Uniform
