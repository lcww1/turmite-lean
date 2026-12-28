import Orient
/-!
Global accounting for the literal LLRRL orbit. No outward site supplies
credit twice. At most one face can be occupied at the observation time.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window Memory Short MillerMirror
open scoped Classical

noncomputable def faces (d t : ℕ) := (band d t).image owner
def back (g : Frame) : Finset P := {g.c,g.e}

theorem aligned_at {d t : ℕ} {g : Frame} (h : g ∈ faces d t) :
    Aligned g ∧ d < Ant.norm g.f := by
  obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp h
  rw [owner_eq]
  exact ⟨aligned z,(Finset.mem_filter.mp m).2⟩

theorem demand (d t : ℕ) :
    ∑ z ∈ band d t, need t z ≤ ∑ g ∈ faces d t, (need t g.a + need t g.b) := by
  have cover : ∀ z ∈ band d t, owner z ∈ faces d t :=
    fun z m => Finset.mem_image_of_mem owner m
  rw [← Finset.sum_fiberwise_of_maps_to cover]
  apply Finset.sum_le_sum
  intro g _
  have sub : (band d t).filter (fun z => owner z = g) ⊆ ({g.a,g.b} : Finset P) := by
    intro z a
    rw [← (Finset.mem_filter.mp a).2]
    simpa using first_pair z
  rw [← Finset.sum_pair g.diff]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => le_max_left _ _)

theorem distinct (g : Frame) : g.c ≠ g.e := by
  intro eq
  have h := ports eq
  cases i : g.i <;> simp [i,right] at h

theorem funded {d t : ℕ} {g : Frame} (m : g ∈ faces d t) {z : P} (k : z ∈ back g) :
    inner z = g.f ∧ d < shell z := by
  obtain ⟨h,u⟩ := aligned_at m
  have a : inner z = g.f := by
    have v := outward g h
    simp only [back,Finset.mem_insert,Finset.mem_singleton] at k
    rcases k with e|e <;> rw [e] <;> tauto
  rw [← (geometry z).2.2.1,a]
  exact ⟨rfl,by omega⟩

theorem supply (d t : ℕ) :
    ∑ z ∈ band d t, give t z ≤ ∑ g ∈ faces d t, (give t g.c + give t g.e) := by
  let pool := (faces d t).biUnion back
  have dis : (↑(faces d t) : Set Frame).PairwiseDisjoint back := by
    intro g m l n ne
    apply Finset.disjoint_left.mpr
    intro z hg hl
    exact ne (faithful (aligned_at m).1 (aligned_at n).1
      ((funded m hg).1.symm.trans (funded n hl).1))
  have p : ∑ z ∈ pool, give t z = ∑ g ∈ faces d t, (give t g.c + give t g.e) := by
    unfold pool
    rw [Finset.sum_biUnion dis]
    exact Finset.sum_congr rfl (fun g _ => Finset.sum_pair (distinct g))
  rw [← p]
  have z : ∑ i ∈ band d t, give t i = ∑ i ∈ (band d t ∪ pool), give t i := by
    apply Finset.sum_subset Finset.subset_union_left
    intro i m k
    obtain ⟨g,n,u⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp m).resolve_left k)
    have unseen : i ∉ sitesRead world t :=
      fun a => k (Finset.mem_filter.mpr ⟨a,(funded n u).2⟩)
    obtain ⟨a,b⟩ := not_seen t i unseen
    unfold give cost
    rw [value_eq,b,a]
    simp
  rw [z,← neg_le_neg_iff,← Finset.sum_neg_distrib,← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun i _ _ => neg_nonneg.mpr (min_le_left _ _))

theorem balance (d t : ℕ) :
    snapshot d t ≤ ∑ g ∈ faces d t, g.due t := by
  rw [Margin.padded d t _ (Finset.Subset.refl (band d t)) (fun _ m => (Finset.mem_filter.mp m).2)]
  calc
    _ = ∑ z ∈ band d t, (need t z + give t z) := by
      apply Finset.sum_congr rfl
      intro z _
      change cost t z = _
      unfold need give
      omega
    _ ≤ _ := by
      simp only [Frame.due, Finset.sum_add_distrib]
      have a := demand d t
      have b := supply d t
      rw [Finset.sum_add_distrib] at a b
      omega

end TurmiteLean.Highways.PhaseOne.Returns
