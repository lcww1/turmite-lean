import Phase.Reveal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}


variable {P : EventP} {L R : Patch}

theorem averageTest {ι : Type} (I : Finset ι) (h : I.Nonempty) (hp : p ∈ Icc (0:ℝ) 1)
    (l : inc P) (H : ι → Cell → EventP) (a : ∀ i ∈ I, ∀ c, inc (H i c))
    (d : ∀ i ∈ I, Tests E P (H i)) (q : ℝ)
    (u : ∀ c ∈ E, (∑ i ∈ I, prob p E (H i c)) ≤ (I.card:ℝ) * q) :
    prob p E P * (1-prob p E P) ≤ q * slopeSum p E (fun A => Bias.bit (P A)) := by
  let F := fun A => Bias.bit (P A)
  let J := fun c => av p E (swing F c)
  have z (c) : 0 ≤ J c := avPos hp fun A => sub_nonneg.mpr (bitLe
    (l ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))))
  have g (i) (m : i ∈ I) : prob p E P * (1-prob p E P) ≤
      ∑ c ∈ E, prob p E (H i c)*J c := by
    refine (reveal hp l (a i m) (d i m)).trans (mul_le_of_le_one_left ?_ ?_)
    · exact Finset.sum_nonneg fun c _ => mul_nonneg (avPos hp fun _ => (bitRange _).1) (z c)
    · nlinarith [sq_nonneg p,hp.2]
  have i : 0 < (I.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h
  apply le_of_mul_le_mul_left _ i
  have b := Finset.sum_le_sum g
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at b
  refine b.trans ?_
  rw [← mul_assoc,slopeSum,Finset.mul_sum]
  refine Finset.sum_le_sum fun c m => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (u c m) (z c)

theorem integrateSlope (hp : p ≤ 1/2) (E : Patch) (F : Patch → ℝ) (rate : ℝ)
    (a : av (1/2) E F ≤ 1)
    (b : ∀ t ∈ Ioo p (1/2), rate * av t E F ≤ slopeSum t E F) :
    av p E F ≤ Real.exp (-(rate * (1/2-p))) := by
  rcases hp.eq_or_lt with rfl|h
  · simpa using a
  let G := fun t => Real.exp (-(rate*(t-p))) * av t E F
  let D := fun t => Real.exp (-(rate*(t-p))) * (slopeSum t E F - rate * av t E F)
  have deriv (t) : HasDerivAt G (D t) t := by
    have u := (((((hasDerivAt_id' t).sub_const p).const_mul rate).neg).exp).mul (avDeriv E F t)
    convert u using 1
    dsimp [D];ring
  obtain ⟨t,c,d⟩ := exists_hasDerivAt_eq_slope G D h
    (fun y _ => (deriv y).continuousAt.continuousWithinAt) (fun y _ => deriv y)
  have u := (eq_div_iff (sub_pos.mpr h).ne').mp d
  have z : 0 ≤ D t := mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (b t c))
  have m : G p ≤ G (1/2) := sub_nonneg.mp (u ▸ mul_nonneg z (sub_pos.mpr h).le)
  have j : G p = av p E F := by simp [G]
  rw [j] at m
  exact m.trans (mul_le_of_le_one_right (Real.exp_pos _).le a)

/-- Quantitative annular cutoff. The inputs are a uniform blocker and a
bound on the sum of the connection probabilities to the test shells. -/
theorem shellCutoff {ι : Type} (I : Finset ι) (i : I.Nonempty) (S : ι → Patch)
    (cut : ∀ j ∈ I, ∀ B ⊆ E, bridge s L R B →
      ∃ z ∈ S j, (∃ x ∈ L, Net s B z x) ∧ (∃ y ∈ R, Net s B z y))
    (hp : 0 ≤ p) (h : p ≤ 1/2) (a : 0 < q) (δ : ℝ)
    (block : prob (1/2) E (bridge s L R) ≤ 1-δ)
    (arms : ∀ c ∈ E, (∑ j ∈ I, prob (1/2) E (asked s (S j) c)) ≤ (I.card:ℝ)*q) :
    prob p E (bridge s L R) ≤ Real.exp (-(δ/q*(1/2-p))) := by
  let P := bridge s L R
  let H := fun j => asked s (S j)
  have up : prob (1/2) E P ≤ 1 := avUnit (by constructor <;>norm_num) fun _ => (bitRange _).2
  refine integrateSlope h E (fun A => Bias.bit (P A)) (δ/q) up ?_
  intro t ht
  have w : t ∈ Icc (0:ℝ) 1 := ⟨hp.trans ht.1.le,ht.2.le.trans (by norm_num)⟩
  have less (F) (l : inc F) : prob t E F ≤ prob (1/2) E F :=
    avRises w.1 (by norm_num) ht.2.le (fun _ _ b => bitLe (l b)) E
  have v := averageTest I i w (bridgeInc s L R) H (fun _ _ => askedInc _ _)
    (fun j b => shellTests (cut j b)) q (fun c m =>
      (Finset.sum_le_sum (fun j _ => less _ (askedInc s (S j) c))).trans (arms c m))
  have z : 0 ≤ prob t E P := avPos w fun _ => (bitRange _).1
  have u : prob t E P ≤ 1-δ := (less _ (bridgeInc s L R)).trans block
  rw [div_mul_eq_mul_div,div_le_iff₀ a,mul_comm _ q]
  exact le_trans (by change δ*prob t E P ≤ prob t E P * (1-prob t E P);nlinarith) v

end
end TurmiteLean.Redraw.Probability.Phase
