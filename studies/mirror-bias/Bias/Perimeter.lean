import Bias.BlockMerge
import Bias.Placements
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {p q : ℝ} {E T A B S U : Patch} {s : Rotor} {x y z u w c e : Cell}
variable {m n : ℕ} {i j : ℤ} {a b d : Cell}

variable {k : ℕ}

theorem areaSlope (hq : 0 < q) (t : p ∈ Icc q (1/2:ℝ)) (h : 2 ≤ m)
    (a : ∀ l ≥ m, 1/2 ≤ av p (squareE (l+1)) (fun A => bit (alternating m l A)))
    (eq : n = m+2*k) :
    ((squareV k).card:ℝ) * (q^(squareE m).card * (1/2)) ≤
      ((squareE m).card:ℝ) * slopeSum p (squareE (n+1)) (benefit (fringe n)) := by
  obtain ⟨j,l⟩ := t
  have hp : p ∈ Icc (0:ℝ) 1 := ⟨hq.le.trans j,by linarith⟩
  let F := benefit (fringe n)
  let f := fun c => av p (squareE (n+1)) (swing F c)
  have v (c) : 0 ≤ f c := avPos hp fun _ => swingPos (moreBenefit _) _ _
  refine le_trans ?_ (countOverlaps (m:=m) (k:=k) (n:=n+1) f v (by omega))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun x r => ?_
  let R := n+2*k+1
  have u : m ≤ R := by unfold R;omega
  have b := fitE (m:=m) (n:=n+1) r (by omega)
  have z := blockMean hp h u (relocate x) (fitV r (by omega))
    (surroundV r (by unfold R;omega)) b (surroundE r (by unfold R;omega)) (a R u)
  have w := blockSlope (moreBenefit (fringe n)) b hq.le j (by linarith)
  rw [Finset.card_image_of_injective _ (relocate x).tileMap.injective] at w
  exact (mul_le_mul_of_nonneg_left z (by positivity)).trans w

theorem perimeterBound (hq : 0 < q) (q₂ : q < 1/2) (h : 2 ≤ m)
    (b : ∀ n ≥ m, ∀ t ∈ Icc q (1/2:ℝ),
      1/2 ≤ av t (squareE (n+1)) (fun A => bit (alternating m n A))) (k : ℕ) :
    ((squareV k).card:ℝ) * (q^(squareE m).card * (1/2)) * (1/2-q) ≤
    ((squareE m).card:ℝ) * ((fringe (m+2*k)).card:ℝ) := by
  let n := m+2*k
  let E := squareE (n+1)
  let F := benefit (fringe n)
  obtain ⟨t,u,g⟩ := avMvt E F q₂
  have l : t ∈ Icc q (1/2:ℝ) := ⟨u.1.le,u.2.le⟩
  have a := areaSlope (k:=k) (n:=n) hq l h (fun i c => b i c t l) rfl
  refine (mul_le_mul_of_nonneg_right a (sub_nonneg.mpr q₂.le)).trans ?_
  rw [mul_assoc,g]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have z : av (1/2) E F ≤ 0 :=
    (avMono (by constructor <;> norm_num) (G:=fun _ => 0) fun A _ =>
      (benefitBounds (fringe n) A).2).trans_eq (avConst _ _ _)
  have w : -((fringe n).card:ℝ) ≤ av q E F :=
    (avConst q E _).symm.le.trans (avMono ⟨hq.le,by linarith⟩ fun A _ =>
      (benefitBounds (fringe n) A).1)
  change av (1/2) E F - av q E F ≤ ((fringe n).card:ℝ)
  linarith

theorem areaImpossible {a b : ℝ} (h : 0 < a) (u : 0 ≤ b) (m : ℕ)
    (bound : ∀ k : ℕ, (2*(k:ℝ)+1)^2*a ≤ b*(m+2*(k:ℝ)+1)) : False := by
  obtain ⟨k,j⟩ := exists_nat_gt (b*(m+1)/a)
  have z := (div_lt_iff₀ h).mp j
  have r : b*((m:ℝ)+2*k+1) ≤ b*(m+1)*(2*k+1) := by
    nlinarith [show 0 ≤ b*m*k by positivity]
  have t := mul_lt_mul_of_pos_right z (by positivity : (0:ℝ) < 2*k+1)
  have w := mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity)
    (show 0 ≤ (2*(k:ℝ)+1)*a by positivity)
  linarith [bound k]

/-- Below one half, at least one finite set contracts. -/
theorem finiteDiscount (hp : 0 ≤ p) (ub : p < 1/2) : Discount p := by
  by_contra bad
  obtain ⟨q,r,t⟩ := exists_between ub
  have hq := hp.trans_lt r
  obtain ⟨m,h,b⟩ := commonScale hp t r bad
  apply areaImpossible (a:=q^(squareE m).card * (1/2) * (1/2-q))
    (b:=((squareE m).card:ℝ) * 8) (by have := sub_pos.mpr t;positivity) (by positivity) m
  intro k
  have j := perimeterBound hq t h b k
  rw [sqSize,fringeSize] at j
  push_cast at j
  linarith

end
end TurmiteLean.Redraw.Probability.Bias
