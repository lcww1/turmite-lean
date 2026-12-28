import Density

/-!
An upper bound from the board alone at first site records.
We only ask for colours in a known square. Zero contributes zero.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short MillerMirror Asymptotics
open Ant hiding norm step run face
open Window hiding walk

def value (k : ℕ) : ℤ :=
  match k with
  | 1 => -2
  | 2 => -4
  | 3 => -1
  | 4 => 2
  | _ => 0

def exterior (d r : ℕ) := (box (r+1)).filter (fun z => d < shell z)

def score (s : State) (d r : ℕ) : ℤ :=
  ∑ z ∈ exterior d r, value (s.symbols (mirror z))

def snapshot (d T : ℕ) := score (walk LLRRL blank T) d (R T)

theorem support (T : ℕ) : sitesRead world T ⊆ box (R T + 1) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
  have lt := Finset.mem_range.mp ht
  rw [sameRadius]
  have h : RRRLL.dist (RRRLL.run start t).site start.site ≤ RRRLL.farthest start T :=
    Finset.le_sup (f := fun u => RRRLL.dist (RRRLL.run start u).site start.site)
      (Finset.mem_range.mpr (by omega : t < T+1))
  have e : (Window.walk world t).p = ((RRRLL.run start t).site.1 + 0,
      (RRRLL.run start t).site.2) := ((RRRLL.rel_shifted 0 start).run t).site
  rw [e]
  change max ((RRRLL.run start t).site.1 - 0).natAbs
    ((RRRLL.run start t).site.2 - 0).natAbs ≤ _ at h
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  omega

theorem value_eq (z : P) (T : ℕ) :
    value ((walk LLRRL blank T).symbols (mirror z)) =
      5 * (turnsOf world T z : ℤ) - 2 * (readsOf world T z : ℤ) := by
  have a := site_clock world T z
  have init : weight (world.v z) = 2 := rfl
  rw [init] at a
  have e : (Window.walk world T).v z % 5 = ((RRRLL.run start T).phase z).val := by
    simpa [world] using ((RRRLL.rel_shifted 0 start).run T).phase z
  have k : value ((walk LLRRL blank T).symbols (mirror z)) =
      2 - (weight ((Window.walk world T).v z) : ℤ) := by
    rw [reflect_all]
    simp only [readBack, twice, weight, pot, e]
    generalize (RRRLL.run start T).phase z = j
    fin_cases j <;> rfl
  omega

/-- All of the excess can be read from a single finite board. -/
theorem snapshot_eq (d T : ℕ) :
    snapshot d T = 5 * (C d T : ℤ) - 2 * (I d T : ℤ) := by
  have sub : band d T ⊆ exterior d (R T) := Finset.filter_subset_filter _ (support T)
  unfold snapshot score
  rw [← Finset.sum_subset sub]
  · simp only [value_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, C, I, total, Nat.cast_sum]
  · intro z hz ne
    have n : z ∉ sitesRead world T := fun h => ne (Finset.mem_filter.mpr
      ⟨h,(Finset.mem_filter.mp hz).2⟩)
    obtain ⟨h,u⟩ := not_seen T z n
    rw [value_eq, h, u]
    simp

/-- A failure requires a positive excess proportional to the distance still to go. -/
theorem failure (d T : ℕ) (h : ¬ Good d T) :
    2 * (R T : ℤ) < 2 * d + 2 + 99 * snapshot d T := by
  rw [snapshot_eq]
  unfold Good at h
  have := I_le d T
  have := reach d T
  omega

/-- Only the inner half of the cuts are tested, and some positive excess is allowed. -/
def BoardCriterion : Prop := ∃ b : ℕ, ∀ t, First t → ∀ d : ℕ, 2*d < R t →
    99 * snapshot d t ≤ (R t : ℤ) + b

theorem dense_board (h : BoardCriterion) : Density := by
  obtain ⟨b,bh⟩ := h
  refine ⟨2,b+2, fun t ht => ?_⟩
  have a (r : ℕ) : r ≤ count t r ∨ R t ≤ 2 * count t r + (b+2) := by
    induction r with
    | zero => exact .inl (Nat.zero_le _)
    | succ r ih =>
      rw [count]
      by_cases g : Good r t
      · rw [ite_eq_left g]; omega
      · rw [ite_eq_right g]
        by_cases k : 2*r < R t
        · have u := bh t ht r k
          have v := failure r t g
          omega
        · omega
  have := a (R t)
  omega

theorem board_conclusion (h : BoardCriterion) :
    ((fun T : ℕ => (R T : ℝ)) =Θ[Filter.atTop] fun T : ℕ => Real.log T) ∧
    ¬ Memory.Highway Short.LLRRL blank ∧ Excursions.DeepRead Short.LLRRL blank :=
  ⟨order (dense_board h), no_highway (dense_board h), returns (dense_board h)⟩

end TurmiteLean.Highways.PhaseOne
