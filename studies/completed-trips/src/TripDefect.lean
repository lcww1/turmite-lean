import TripDirect
/-!
With b shared spare slots, testing one connected interval at a time can
spend the same spare twice. A Hall witness uses a set of trips. A smallest
obstruction has more than q internal users at every trip it includes.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.Windows
open Finset
open scoped Classical

variable {α : Type*} [Fintype α] (elig : α → Finset ℕ) (q b : ℕ)

noncomputable def confined (u : Finset ℕ) := univ.filter (fun i => elig i ⊆ u)
def Allows := ∀ u : Finset ℕ, (confined elig u).card ≤ u.card*q + b

noncomputable def places (u : Finset ℕ) : Finset ((ℕ × ℕ) ⊕ ℕ) :=
  (u ×ˢ range q).disjSum (range b)

def WithSpares := ∃ f : α → (ℕ × ℕ) ⊕ ℕ, Function.Injective f ∧
    ∀ i, f i ∈ places q b (elig i)

theorem capacity (u : Finset ℕ) : (places q b u).card = u.card*q+b := by
  simp [places,card_product]

theorem more {u v : Finset ℕ} (p : u ⊆ v) : places q b u ⊆ places q b v := by
  rintro (⟨j,n⟩|m)
  · simp only [places,inl_mem_disjSum,mem_product]; exact fun a => ⟨p a.1,a.2⟩
  · simp [places]

theorem defect : WithSpares elig q b ↔ Allows elig q b := by
  constructor
  · rintro ⟨f,inj,m⟩ u
    rw [← card_image_of_injective _ inj,← capacity]
    apply card_le_card
    intro v h
    obtain ⟨i,z,rfl⟩ := mem_image.mp h
    exact more _ _ (mem_filter.mp z).2 (m i)
  · intro a
    apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i => places q b (elig i))).mp
    intro s
    by_cases hs : s.Nonempty
    · have sub : s ⊆ confined elig (s.biUnion elig) := fun i h =>
        mem_filter.mpr ⟨mem_univ _,fun _ v => mem_biUnion.mpr ⟨i,h,v⟩⟩
      have u := (card_le_card sub).trans (a (s.biUnion elig))
      rw [← capacity] at u
      refine u.trans (card_le_card ?_)
      rintro (⟨j,n⟩|m) v
      · obtain ⟨w,p⟩ := mem_product.mp (inl_mem_disjSum.mp v)
        obtain ⟨i,e,d⟩ := mem_biUnion.mp w
        exact mem_biUnion.mpr ⟨i,e,inl_mem_disjSum.mpr (mem_product.mpr ⟨d,p⟩)⟩
      · obtain ⟨i,h⟩ := hs
        exact mem_biUnion.mpr ⟨i,h,inr_mem_disjSum.mpr (inr_mem_disjSum.mp v)⟩
    · simp [not_nonempty_iff_eq_empty.mp hs]

def Crowded (u : Finset ℕ) : Prop :=
  ∀ j ∈ u, q < ((confined elig u).filter (fun i => j ∈ elig i)).card

theorem crowded_iff : WithSpares elig q b ↔
    ∀ u, Crowded elig q u → (confined elig u).card ≤ u.card*q+b := by
  rw [defect]
  refine ⟨fun h u _ => h u,fun h v => ?_⟩
  induction v using Finset.strongInductionOn with
  | _ v ih =>
    by_cases dense : Crowded elig q v
    · exact h v dense
    unfold Crowded at dense
    push Not at dense
    obtain ⟨j,m,l⟩ := dense
    have p := ih (v.erase j) (erase_ssubset m)
    have w : (confined elig v).filter (fun i => j ∉ elig i) ⊆ confined elig (v.erase j) := by
      intro i e
      obtain ⟨z,t⟩ := mem_filter.mp e
      refine mem_filter.mpr ⟨mem_univ _,fun x r => mem_erase.mpr ⟨?_,(mem_filter.mp z).2 r⟩⟩
      exact fun f => t (f ▸ r)
    have n := (card_le_card w).trans p
    have c := card_filter_add_card_filter_not (s:=confined elig v) (fun i => j ∈ elig i)
    have eq : v.card*q = (v.erase j).card*q+q := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,card_erase_add_one m]
    omega
end TurmiteLean.Highways.Windows
