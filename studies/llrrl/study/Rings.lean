import PhaseOne

/-! Port rings. Ring d+1 consists of edges whose farther incident face has
radius d+1. All counts are pre-turn and the landing at T is excluded. -/
set_option autoImplicit false

namespace TurmiteLean.Highways.PhaseOne
open Ant hiding norm
open Window

def box (r : ℕ) : Finset P :=
  let side := Finset.Icc (1 - (r:ℤ)) (r:ℤ)
  side ×ˢ side

theorem box_iff (z : P) (r : ℕ) : z ∈ box r ↔ shell z ≤ r := by
  simp only [box, Finset.mem_product, Finset.mem_Icc, shell, ends]
  split <;> simp only [nw, Ant.norm] <;> omega

theorem box_size (r : ℕ) : (box r).card = 4*r*r := by
  simp only [box, Finset.card_product, Int.card_Icc]
  have e : ((r:ℤ)+1-(1-r)).toNat = 2*r := by omega
  rw [e]
  ring

def rim (d : ℕ) := box (d+1) \ box d

theorem rim_size (d : ℕ) : (rim d).card = 8*d + 4 := by
  have h : box d ⊆ box (d+1) :=
    fun z hz => (box_iff z _).mpr (Nat.le_succ_of_le ((box_iff z _).mp hz))
  rw [rim, Finset.card_sdiff_of_subset h, box_size, box_size]
  exact Nat.sub_eq_of_eq_add (by ring)

theorem rim_iff (z : P) (d : ℕ) : z ∈ rim d ↔ shell z = d+1 := by
  rw [rim, Finset.mem_sdiff, box_iff, box_iff]
  omega

def readsRing (d T : ℕ) := ∑ z ∈ rim d, readsOf world T z
def crossesRing (d T : ℕ) := ∑ z ∈ rim d, turnsOf world T z

/-- After 99 reads per port *on average* no further failure can occur.
This is pointwise in T. No hypothesis about how the reads are distributed. -/
theorem clock (d T : ℕ) :
    5 * crossesRing d T ≤ 2 * readsRing d T + 2 * (8*d+4) := by
  have e : 2 * (8*d+4) = ∑ _z ∈ rim d, 2 := by simp [rim_size, Nat.mul_comm]
  rw [e, crossesRing, readsRing, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have h := site_clock world T z
  have init : weight (world.v z) = 2 := rfl
  rw [init] at h
  omega

theorem automatic (d T : ℕ) (many : 99 * (8*d+4) ≤ readsRing d T) :
    99 * crossesRing d T ≤ 40 * readsRing d T := by
  have := clock d T
  omega

theorem forever (d T : ℕ) (many : 99 * (8*d+4) ≤ readsRing d T) :
    ∀ t ≥ T, 99 * crossesRing d t ≤ 40 * readsRing d t := by
  intro t ht
  apply automatic
  refine many.trans (Finset.sum_le_sum ?_)
  intro p _
  unfold readsOf
  apply Finset.card_le_card
  intro a ha
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.range_mono ht mem,eq⟩

/-- While a ring is young, the number of *its own* reads to test is linear in its radius. -/
def Young (d T : ℕ) : Prop :=
  readsRing d T < 99 * (8*d+4) → 99 * crossesRing d T ≤ 40 * readsRing d T

theorem split_sum (d T : ℕ) (f : P → ℕ) (zero : ∀ z, z ∉ sitesRead world T → f z = 0) :
    total f d T = ∑ z ∈ rim d, f z + total f (d+1) T := by
  have eq : band d T = (rim d ∩ sitesRead world T) ∪ band (d+1) T := by
    ext z
    simp only [band, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, rim_iff]
    by_cases m : z ∈ sitesRead world T <;> simp [m]; omega
  have dis : Disjoint (rim d ∩ sitesRead world T) (band (d+1) T) := by
    rw [Finset.disjoint_left]
    intro z hz h
    have := (rim_iff z d).mp (Finset.mem_inter.mp hz).1
    have := (Finset.mem_filter.mp h).2
    omega
  unfold total
  rw [eq, Finset.sum_union dis]
  congr 1
  exact Finset.sum_subset Finset.inter_subset_left fun z h k =>
    zero z (fun a => k (Finset.mem_inter.mpr ⟨h,a⟩))

theorem not_seen (T : ℕ) (z : P) (h : z ∉ sitesRead world T) :
    readsOf world T z = 0 ∧ turnsOf world T z = 0 := by
  have e : ∀ t ∈ Finset.range T, (Window.walk world t).p ≠ z :=
    fun t ht he => h (Finset.mem_image.mpr ⟨t,ht,he⟩)
  unfold readsOf turnsOf
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨e, fun t ht h' => e t ht h'.1⟩

theorem split_I (d T : ℕ) : I d T = readsRing d T + I (d+1) T :=
  split_sum d T _ fun z hz => (not_seen T z hz).1
theorem split_C (d T : ℕ) : C d T = crossesRing d T + C (d+1) T :=
  split_sum d T _ fun z hz => (not_seen T z hz).2

/-- Only finitely many rings matter at a given prefix. -/
theorem aggregate (d T : ℕ) (ok : ∀ j ≥ d, Young j T) :
    99 * C d T ≤ 40 * I d T := by
  suffices aux : ∀ k b : ℕ, d ≤ b → (sitesRead world T).sup shell ≤ b+k →
      99 * C b T ≤ 40 * I b T from
    aux _ d le_rfl (Nat.le_add_left _ _)
  intro k
  induction k with
  | zero =>
    intro b _ h
    have empty : band b T = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨mem,gt⟩ := Finset.mem_filter.mp hz
      have hh := Finset.le_sup (f := shell) mem
      omega
    simp [C,total,empty]
  | succ k ih =>
    intro b db h
    have a := ih (b+1) (by omega) (by omega)
    have m : 99 * crossesRing b T ≤ 40 * readsRing b T := by
      by_cases c : 99*(8*b+4) ≤ readsRing b T
      · exact automatic b T c
      · exact ok b db (by omega)
    rw [split_C b,split_I b]
    omega

/-- A balanced cut may be followed or preceded by arbitrarily many exceptions. -/
def Good (d T : ℕ) : Prop := 99 * C d T ≤ 40 * H d T

theorem good_of_young (d T : ℕ) (ok : ∀ j ≥ d, Young j T) : Good d T :=
  (aggregate d T ok).trans (Nat.mul_le_mul_left _ (I_le d T))

theorem contract (d T : ℕ) (good : Good d T) :
    (H (d+1) T : ℝ) ≤ 98/99 * H d T + 7 := by
  have loc := local_time d T
  unfold Good at good
  have h : 99 * H (d+1) T ≤ 98 * H d T + 693 := by omega
  have a : (99:ℝ) * H (d+1) T ≤ 98 * H d T + 693 := by exact_mod_cast h
  linarith

end TurmiteLean.Highways.PhaseOne
