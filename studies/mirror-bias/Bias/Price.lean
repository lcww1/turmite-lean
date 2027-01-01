import Bias.Switch
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}

open scoped symmDiff

theorem colour {z : Rotor} {m : Mask} (v : Word)
    (h : (fun _ => z : Tiles) ∈ fits m) :
    mass v {z} ^ m.card ≤ weight v m := by
  rw [product_weight v h,Finset.prod_const]
  exact pow_le_pow_of_le_one (by simp) prob_le_one Finset.card_image_le

theorem roundTrip (V : Both v) {x} (k : Locks.Good v x) {z} (ok : can x z) :
    chance v z ^ 2 ≤ (kernel v x (dest x z)).toReal * (kernel v (dest x z) x).toReal := by
  obtain ⟨f,h⟩ := nonempty_of_measure_ne_zero k.1
  have g := chooseExit k ok h
  have t := quickEdge V h g
  have u : (fun _ => z : Tiles) ∈ fits (pairMask z) := by
    intro d hd
    simp [pairMask] at hd
    rcases hd with rfl|rfl <;> rfl
  have sub : ∀ d ∈ dest x z, d.1 = (0,0) ∨ d.1 = nbr z → d.2 = z := by
    intro d m e
    rcases Finset.mem_union.mp (Finset.symmDiff_subset_union m) with i|i
    · exact g _ i e
    · exact (u _ i).symm
  have smallD (m : Mask) : (fun _ => z : Tiles) ∈ fits (pairMask z \ m) :=
    fun _ i => u _ (Finset.mem_sdiff.mp i).1
  have p : kernel v x (dest x z) ≠ 0 := ((weight_pos V (smallD x)).trans_le t).ne'
  obtain ⟨f',h'⟩ := nonempty_of_measure_ne_zero (odd_change k.1 p).1
  have a := quickEdge V h' sub
  rw [show dest (dest x z) z = x by ext i;simp only [dest,Finset.mem_symmDiff];tauto] at a
  let A := pairMask z \ x
  let B := pairMask z \ dest x z
  have le : A.card + B.card = 2 := by
    rw [← Finset.card_union_of_disjoint (show Disjoint A B from Finset.disjoint_left.mpr
      (by intro d; simp [A,B,dest];tauto))]
    rw [show A ∪ B = pairMask z by ext i;simp [A,B,dest];tauto]
    cases z <;> simp [pairMask,neighborX]

  rw [chance,← ENNReal.toReal_pow,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top
    (by rw [← atom V];exact measure_ne_top _ _) (by rw [← atom V];exact measure_ne_top _ _))
  rw [← le,pow_add]
  exact mul_le_mul' ((colour v (smallD x)).trans t) ((colour v (smallD (dest x z))).trans a)

theorem gains (V : Both v) {x} (k : Locks.Good v x) {z} (ok : can x z) :
    chance v z ^ 2 ≤ (kernel v x (dest x z)).toReal * predict V short (dest x z) := by
  have b := roundTrip V k ok
  have r : x = dest (dest x z) z := by ext; simp only [dest,Finset.mem_symmDiff];tauto
  have e : short (dest x z) x = 1 := ite_eq_left ⟨z,r⟩
  have h := atPoint V (sh01 (dest x z)) (dest x z) x
  rw [e,mul_one] at h
  exact b.trans (mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg)

theorem firstCost (V : Both v) {x} (k : Locks.Good v x) {z} (ok : can x z) :
    chance v z ^ (if ((0,0),z) ∈ x then 1 else 2 : ℕ) ≤ (kernel v x (dest x z)).toReal := by
  obtain ⟨f,h⟩ := nonempty_of_measure_ne_zero k.1
  rw [chance,← ENNReal.toReal_pow]
  apply ENNReal.toReal_mono (by rw [← atom V];exact measure_ne_top _ _)
  refine le_trans ?_ (quickEdge V h (chooseExit k ok h))
  have u : (fun _ => z : Tiles) ∈ fits (pairMask z \ x) := by
    intro d hd
    have i := (Finset.mem_sdiff.mp hd).1
    simp [pairMask] at i
    rcases i with rfl|rfl <;> rfl
  refine le_trans ?_ (colour v u)
  apply pow_le_pow_of_le_one (by simp) prob_le_one
  split
  next h =>
    have sub : pairMask z \ x ⊆ {(nbr z,z)} := by
      intro d hd
      obtain ⟨a,c⟩ := Finset.mem_sdiff.mp hd
      rcases Finset.mem_insert.mp a with rfl|t
      · exact (c h).elim
      · exact t
    exact (Finset.card_le_card sub).trans (by simp)
  next =>
    exact (Finset.card_le_card Finset.sdiff_subset).trans (by cases z <;> simp [pairMask,neighborX])

theorem twoPoints (V : Both v) {f : Mask → ℝ} (h : UnitF f) (x y z : Mask) (ne : y ≠ z) :
    (kernel v x y).toReal * f y + (kernel v x z).toReal * f z ≤ P V f x := by
  have g (u) := (integrable_const (μ := trans V x) (f u)).indicator (measurableSet_singleton u)
  have a := integral_mono ((g y).add (g z)) (integr h) (by
    intro i
    by_cases b : i = y
    · subst i;simp [ne]
    by_cases c : i = z
    · subst i;simp [Ne.symm ne]
    simpa [b,c] using (h i).1)
  simp only [Pi.add_apply] at a
  rw [integral_add (g y) (g z)] at a
  simpa only [P,integral_indicator (measurableSet_singleton _),setIntegral_const,
    measureReal_def,atom,smul_eq_mul] using a

theorem distinct (x : Mask) {r l : Rotor} (ne : r ≠ l) : dest x r ≠ dest x l := by
  intro eq
  have a := congrArg (fun t => x ∆ t) eq
  simp only [dest,change] at a
  have b : ((0,0),r) ∈ pairMask l := a ▸ (by simp [pairMask] : ((0,0),r) ∈ pairMask r)
  simp [pairMask,ne] at b

end
end TurmiteLean.Redraw.Probability.Bias
