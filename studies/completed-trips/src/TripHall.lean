import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Order.Interval.Finset.Nat
import DisjointGaps
/-!
First-to-fourth windows. The only combinatorial dependency here is the
finite marriage theorem. Separate trips are numbered consecutively.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.Windows
open Finset
open scoped Classical

variable {α : Type*} [Fintype α] (lo hi : α → ℕ) (q : ℕ)

noncomputable def jobs (a b : ℕ) : Finset α :=
  univ.filter (fun i => a ≤ lo i ∧ hi i ≤ b)

def Room := ∀ a b : ℕ, a ≤ b → (jobs lo hi a b).card ≤ (b+1-a)*q

noncomputable def choices (i : α) := Icc (lo i) (hi i) ×ˢ range q

def Assignment := ∃ f : α → ℕ × ℕ, Function.Injective f ∧
  ∀ i, f i ∈ choices lo hi q i

theorem necessity (m : Assignment lo hi q) : Room lo hi q := by
  obtain ⟨f,inj,h⟩ := m
  intro a b _
  rw [← card_image_of_injective _ inj]
  have sub : (jobs lo hi a b).image f ⊆ Icc a b ×ˢ range q := by
    intro z hz
    obtain ⟨i,u,rfl⟩ := mem_image.mp hz
    obtain ⟨l,r⟩ := (mem_filter.mp u).2
    obtain ⟨v,w⟩ := mem_product.mp (h i)
    obtain ⟨s,t⟩ := mem_Icc.mp v
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨l.trans s,t.trans r⟩,w⟩
  simpa [card_product,Nat.card_Icc] using card_le_card sub

/-- A family whose union has a hole splits strictly into two smaller
families. For a connected union one interval inequality suffices. -/
theorem subsets (legal : ∀ i, lo i ≤ hi i) (room : Room lo hi q)
    (s : Finset α) : s.card ≤ (s.biUnion (fun i => Icc (lo i) (hi i))).card * q := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let w := fun i => Icc (lo i) (hi i)
    let U := s.biUnion w
    have inside : ∀ i ∈ s, w i ⊆ U := fun i h _ e => mem_biUnion.mpr ⟨i,h,e⟩
    by_cases ne : s.Nonempty
    · have nu : U.Nonempty := by
        obtain ⟨i,u⟩ := ne
        exact ⟨lo i,inside i u (mem_Icc.mpr ⟨le_rfl,legal i⟩)⟩
      let a := U.min' nu
      let b := U.max' nu
      have la : a ∈ U := min'_mem _ _
      have rb : b ∈ U := max'_mem _ _
      by_cases ok : Icc a b ⊆ U
      · have h : s ⊆ jobs lo hi a b := by
          intro i u
          have v : lo i ∈ U := inside i u (mem_Icc.mpr ⟨le_rfl,legal i⟩)
          have z : hi i ∈ U := inside i u (mem_Icc.mpr ⟨legal i,le_rfl⟩)
          exact mem_filter.mpr ⟨mem_univ _,min'_le _ _ v,le_max' _ _ z⟩
        have j : b+1-a ≤ U.card := by simpa [Nat.card_Icc] using card_le_card ok
        exact (card_le_card h).trans ((room a b (min'_le _ _ rb)).trans (Nat.mul_le_mul_right _ j))
      · obtain ⟨k,hk,x⟩ := not_subset.mp ok
        obtain ⟨p,r⟩ := mem_Icc.mp hk
        have cut : ∀ i ∈ s, hi i < k ∨ k < lo i := by
          intro i e
          by_contra! v
          exact x (inside i e (mem_Icc.mpr ⟨v.2,v.1⟩))
        let A := s.filter (fun i => hi i < k)
        let B := s.filter (fun i => ¬ hi i < k)
        have left : A ⊂ s := by
          refine ⟨filter_subset _ _,fun z => ?_⟩
          obtain ⟨i,e,g⟩ := mem_biUnion.mp rb
          have := (mem_Icc.mp g).2
          have : hi i < k := (mem_filter.mp (z e)).2
          omega
        have right : B ⊂ s := by
          refine ⟨filter_subset _ _,fun z => ?_⟩
          obtain ⟨i,e,g⟩ := mem_biUnion.mp la
          have := (mem_Icc.mp g).1
          have := (cut i e).resolve_left (mem_filter.mp (z e)).2
          omega
        have dis : Disjoint (A.biUnion w) (B.biUnion w) := by
          apply disjoint_left.mpr
          intro z u v
          obtain ⟨i,h,m⟩ := mem_biUnion.mp u
          obtain ⟨j,g,n⟩ := mem_biUnion.mp v
          have l : hi i < k := (mem_filter.mp h).2
          have r := (cut j (mem_filter.mp g).1).resolve_left (mem_filter.mp g).2
          exact (not_lt_of_ge (mem_Icc.mp m).2) (l.trans (r.trans_le (mem_Icc.mp n).1))
        have union : A ∪ B = s := filter_union_filter_not_eq _ _
        have card : A.card + B.card = s.card := card_filter_add_card_filter_not _
        have sum : (A.biUnion w).card + (B.biUnion w).card = U.card := by
          rw [← card_union_of_disjoint dis,← union_biUnion,union]
        change s.card ≤ U.card*q
        rw [← card,← sum,Nat.add_mul]
        exact Nat.add_le_add (ih A left) (ih B right)
    · simp [not_nonempty_iff_eq_empty.mp ne]

theorem assign_iff (legal : ∀ i, lo i ≤ hi i) :
    Assignment lo hi q ↔ Room lo hi q := by
  refine ⟨necessity lo hi q,fun h => ?_⟩
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (choices lo hi q)).mp
  intro s
  have e : s.biUnion (choices lo hi q) =
      s.biUnion (fun i => Icc (lo i) (hi i)) ×ˢ range q := by
    ext z
    simp only [choices,mem_biUnion,mem_product]
    constructor
    · rintro ⟨i,m,v,w⟩
      exact ⟨⟨i,m,v⟩,w⟩
    · rintro ⟨⟨i,m,v⟩,w⟩
      exact ⟨i,m,v,w⟩
  rw [e,card_product,card_range]
  exact subsets lo hi q legal h s
end TurmiteLean.Highways.Windows
