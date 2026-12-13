import TurmiteLean.Parity.ReturnReserve

/-! A criterion independent of the location of a maximizing return.
An interval of low scores needs storage only insofar as a later rise
can use the earlier fall. This is a condition on ordered triples. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias

def Shallow (c : Nat) (xs : List Int) :=
  ∀ a z b : Int, [a,z,b].Sublist xs → min a b - z ≤ (c : Int)

private theorem join_shallow (c : Nat) (p q : List Int) (left : Drops c p)
    (right : Climbs c q) : Shallow c (p++q) := by
  intro a z b hit
  have fall (m : [a,z].Sublist p) : a-z ≤ c := List.pairwise_iff_forall_sublist.mp left m
  have rise (m : [z,b].Sublist q) : b-z ≤ c := List.pairwise_iff_forall_sublist.mp right m
  obtain ⟨u,v,eq,lp,rq⟩ := List.sublist_append_iff.mp hit
  cases u with
  | nil =>
    simp at eq
    subst v
    have := rise ((List.sublist_append_right [a] [z,b]).trans rq)
    omega
  | cons x xs =>
    simp only [List.cons_append,List.cons.injEq] at eq
    obtain ⟨rfl,rest⟩ := eq
    cases xs with
    | nil =>
      simp at rest
      subst v
      have := rise rq
      omega
    | cons y ys =>
      simp only [List.cons_append,List.cons.injEq] at rest
      obtain ⟨rfl,_⟩ := rest
      have := fall ((List.sublist_append_left [a,z] ys).trans lp)
      omega

/-- There is no loss of precision exactly when no dip between two
returns is deeper than c on *both* sides. We allow the two endpoints
of the gap among the sampled clocks. -/
theorem valleys (c h : Nat) (p q : List Int)
    (pre : ∀ z ∈ p, z ≤ (h : Int)) (post : ∀ z ∈ q, z ≤ (h : Int)) :
    unpaid c (p ++ (h : Int)::q) = h ↔ Shallow c (0::(p ++ (h : Int)::q)) := by
  rw [exact_iff c h p q pre post,← List.cons_append]
  constructor
  · rintro ⟨left,right⟩
    apply join_shallow c _ _ left
    exact List.pairwise_cons.mpr ⟨fun z hz => by have := post z hz; omega,right⟩
  · intro all
    constructor
    · apply List.pairwise_iff_forall_sublist.mpr
      intro a z hit
      have high : a ≤ (h : Int) := by
        have m := hit.subset (List.mem_cons_self ..)
        rcases List.mem_cons.mp m with rfl|m
        · omega
        exact pre _ m
      have right : [(h : Int)].Sublist (h::q) := List.sublist_append_left _ q
      have := all a z h (hit.append right)
      omega
    · apply List.pairwise_iff_forall_sublist.mpr
      intro z b hit
      have high := post b (hit.subset (by simp))
      have := all h z b (List.sublist_append_of_sublist_right (hit.cons_cons _))
      omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias
