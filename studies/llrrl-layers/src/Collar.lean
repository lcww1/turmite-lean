import Uniform

/- A whole layer can be surrounded by successively thicker annuli.
Uses Josh Miller's faceSet_window and the box count from the LLRRL study. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Uniform
open Ant hiding norm box shell
open Window
open PhaseOne (box box_iff box_size shell)

def band (r j : ℕ) := {f : P | r ≤ Ant.norm f + j ∧ Ant.norm f ≤ r+j}
noncomputable def visits (p : Fin 5) (r j T : ℕ) := windowTime (band r j) (world p) T

theorem near {f g : P} (h : Neighbour f g) :
    Ant.norm f ≤ Ant.norm g + 1 ∧ Ant.norm g ≤ Ant.norm f + 1 := by
  unfold Neighbour at h
  simp only [Ant.norm]
  have a : |f.1-g.1| ≤ 1 := h.1.le
  have b : |f.2-g.2| ≤ 1 := h.2.le
  rw [abs_le] at a b
  omega

theorem wider (r j : ℕ) : expand (band r j) ⊆ band r (j+1) := by
  rintro g (a|⟨f,a,e⟩)
  · simp only [band, Set.mem_ofPred_eq] at *
    omega
  · have h := near e
    simp only [band, Set.mem_ofPred_eq] at *
    omega

/-- The incident sites occupy a square with a square removed. -/
theorem inside {r j : ℕ} {z : P} (h : Touches (band r j) z) :
    z ∈ box (r+j+1) \ box (r-j-1) := by
  have e := near (ends_neighbour z)
  have pos : 0 < shell z := by
    by_contra! a
    have b := (box_iff z 0).mpr a
    simp only [box, Finset.mem_product, Finset.mem_Icc] at b
    omega
  rw [Finset.mem_sdiff, box_iff, box_iff]
  simp only [Touches, band, Set.mem_ofPred_eq] at h
  unfold shell at *
  omega

theorem area (r j : ℕ) (hj : j < r) :
    (box (r+j+1) \ box (r-j-1)).card = 16*r*(j+1) := by
  have sub : box (r-j-1) ⊆ box (r+j+1) := by
    intro z a
    rw [box_iff] at a ⊢
    omega
  rw [Finset.card_sdiff_of_subset sub, box_size, box_size]
  apply Nat.sub_eq_of_eq_add
  have e : r = r-j-1+(j+1) := by omega
  conv_lhs => rw [e]
  conv_rhs => lhs; rw [e]
  ring

theorem supply (p : Fin 5) (r j T : ℕ) (hj : j < r) :
    stock (band r j) (world p) T ≤ 16*r*(j+1)*weight p.val := by
  classical
  let s := (sitesRead (world p) T).filter (Touches (band r j))
  have a : s ⊆ box (r+j+1) \ box (r-j-1) :=
    fun _ hz => inside (Finset.mem_filter.mp hz).2
  have b := Finset.card_le_card a
  rw [area r j hj] at b
  change (∑ _z ∈ s, weight p.val) ≤ _
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ b

theorem step_bound (p : Fin 5) (r j T : ℕ) (hj : j < r) :
    (visits p r j T : ℝ) ≤ 49/50 * visits p r (j+1) T +
      49/100 * (16*r*((j:ℝ)+1)*weight p.val) + 7 := by
  have dis : Disjoint (band r j) (offFaces (world p)) := by
    refine Set.disjoint_left.mpr ?_
    intro f hf he
    have e : f = (0,0) := off p he
    have u : r ≤ Ant.norm f + j := hf.1
    rw [e] at u
    simp [Ant.norm] at u
    omega
  have w := faceSet_window _ (pose p) _ dis T
  have a : (windowTime (expand (band r j)) (world p) T : ℝ) ≤ visits p r (j+1) T := by
    exact_mod_cast windowTime_mono (wider r j) (world p) T
  have b : (stock (band r j) (world p) T : ℝ) ≤ 16*r*((j:ℝ)+1)*weight p.val := by
    exact_mod_cast supply p r j T hj
  unfold visits at *
  linarith

/-- The affine term is a supersolution of the inhomogeneous recurrence. -/
theorem layers (p : Fin 5) (r T n j : ℕ) (h : j+n=r) :
    (visits p r j T : ℝ) ≤ (49/50:ℝ)^n*T +
      392*weight p.val*r*((j:ℝ)+50) + 350 := by
  induction n generalizing j with
  | zero =>
    have a : (visits p r j T : ℝ) ≤ T := by
      exact_mod_cast (windowTime_mono (Set.subset_univ (band r j)) (world p) T).trans_eq
        (windowTime_univ _ _)
    rw [pow_zero,one_mul]
    exact a.trans (by have : 0 ≤ 392*(weight p.val:ℝ)*r*((j:ℝ)+50) := by positivity
                      linarith)
  | succ n ih =>
    have k := ih (j+1) (by omega)
    push_cast at k
    rw [pow_succ]
    linarith [step_bound p r j T (by omega)]

/-- Unconditional, for every time, radius and uniform phase. -/
theorem single_layer (p : Fin 5) (r T : ℕ) :
    (visits p r 0 T : ℝ) ≤ (49/50:ℝ)^r*T + (19600:ℝ)*weight p.val*r + 350 := by
  have a := layers p r T r 0 (zero_add r)
  push_cast at a
  linarith

end TurmiteLean.Highways.Uniform
