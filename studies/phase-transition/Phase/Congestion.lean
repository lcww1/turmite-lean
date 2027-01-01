import Phase.Packing
import Phase.Cutoff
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

variable {L R D : Patch} {V : Set Cell}

theorem hitCut (h : bridge s L R D) (a : separates L R V) :
    ∃ c ∈ D, gradient s V c ≠ 0 := by
  obtain ⟨x,b,y,e,f⟩ := h
  by_contra! g
  have w : side V x = side V y := by
    clear e
    induction f with
    | self => rfl
    | @step u w c _ m l ih =>
      refine ih.trans ?_
      have j := sub_eq_zero.mp (show side V (lo s c) - side V (hi s c) = 0 from g c m)
      rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact j
      · exact j.symm
  simp [side,a.1 x b,a.2 y e] at w

/-- Count distinct traversals with edge congestion at most two. -/
def threads (s : Rotor) (L R E : Patch) (m : ℕ) :=
  ∃ D : Fin m → Patch, (∀ i, D i ⊆ E ∧ bridge s L R (D i)) ∧
    ∀ c ∈ E, (Finset.univ.filter fun i => c ∈ D i).card ≤ 2

theorem twoCut (h : threads s L R E n) (a : separates L R V) : (n:ℤ) ≤ 2*cutSize s E V := by
  obtain ⟨D,h,g⟩ := h
  let F (i) (c) := if c ∈ D i ∧ gradient s V c ≠ 0 then (1:ℤ) else 0
  calc
    (n:ℤ) = ∑ _i : Fin n, (1:ℤ) := by simp
    _ ≤ ∑ i : Fin n, ∑ c ∈ E, F i c := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨c,b,d⟩ := hitCut (h i).2 a
      have u := Finset.single_le_sum (f:=F i) (fun t _ => by unfold F;split <;> omega) ((h i).1 b)
      simpa only [F,ite_eq_left (And.intro b d)] using u
    _ ≤ 2*cutSize s E V := by
      rw [Finset.sum_comm,cutSize,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c m
      by_cases e : gradient s V c = 0
      · simp [F,e]
      have b : ((Finset.univ.filter fun i => c ∈ D i).card : ℤ) ≤ 2 := by exact_mod_cast g c m
      simp only [F,e,ne_eq,not_false_eq_true,and_true,ite_false,← Finset.sum_filter,
        Finset.sum_const,nsmul_eq_mul,mul_one]
      exact b

theorem threadBound (hp : 0 ≤ p) (h : p ≤ 1/2) (b : prob p E (bridge s L R) < 1)
    (N : ℕ) (m : Patch → ℕ) (u : ∀ A ⊆ E, m A ≤ N)
    (g : ∀ A ⊆ E, threads s L R A (m A)) :
    av p E (fun A => (m A:ℝ)) ≤ 2 * (prob p E (bridge s L R) / (1-prob p E (bridge s L R))) := by
  apply capacity hp h (bridgeInc _ _ _) b N m u
  intro A i j a
  apply packing
  intro V e
  have := twoCut (g A i) e
  omega

/-- A quantitative bound given an annulus with N candidate entries, a
    uniform blocker, and a bound on average fair shell queries. -/
theorem manyStarts {ι : Type} (I : Finset ι) (i : I.Nonempty) (S : ι → Patch)
    (cut : ∀ j ∈ I, ∀ B ⊆ E, bridge s L R B →
      ∃ z ∈ S j, (∃ x ∈ L, Net s B z x) ∧ (∃ y ∈ R, Net s B z y))
    (hp : 0 ≤ p) (h : p ≤ 1/2) (a : 0 < q) {δ : ℝ} (d : 0 < δ)
    (block : prob (1/2) E (bridge s L R) ≤ 1-δ)
    (arms : ∀ c ∈ E, (∑ j ∈ I, prob (1/2) E (asked s (S j) c)) ≤ (I.card:ℝ)*q)
    (N : ℕ) (m : Patch → ℕ) (u : ∀ A ⊆ E, m A ≤ N)
    (g : ∀ A ⊆ E, threads s L R A (m A))
    (count : N*t ≤ av p E (fun A => (m A:ℝ))) :
    N*t ≤ 2 * (Real.exp (-(δ/q*(1/2-p))) / δ) := by
  let P := bridge s L R
  have e : prob p E P ≤ prob (1/2) E P :=
    avRises hp (by norm_num) h (fun _ _ b => bitLe (bridgeInc _ _ _ b)) E
  have j := e.trans block
  have b : prob p E P < 1 := by linarith
  refine (count.trans (threadBound hp h b N m u g)).trans ?_
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (Real.exp_pos _).le
    (shellCutoff I i S cut hp h a δ block arms) d (by linarith)) (by norm_num)

end
end TurmiteLean.Redraw.Probability.Phase
