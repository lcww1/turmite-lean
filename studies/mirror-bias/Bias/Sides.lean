import Bias.Swivel
import Bias.Amplify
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

theorem fourChoices (h : m ≤ n) (a : x ∈ squareV m) (b : farNet s (squareV n) x A) :
    sideArm s m n (fun z => z.1) A ∨ sideArm s m n (fun z => -z.1) A ∨
    sideArm s m n (fun z => z.2) A ∨ sideArm s m n (fun z => -z.2) A := by
  obtain ⟨y,o,t⟩ := b
  obtain ⟨c,d,u,i,w,j,l,g⟩ := lastOutside t a (fun q => o (sqGrow h q))
  have r : farNet s (squareV n) u (A \ squareE m) := by
    have f : c ∈ A \ squareE m := Finset.mem_sdiff.mpr ⟨d,by rw [sqLink l];tauto⟩
    have v : squareE m ⊆ incident s (squareV m) := by rw [← sqInternal s];exact nearOfIn
    exact ⟨y,o,appendNet (.step .self f l)
      (liftNet (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) v) g)⟩
  have e : u.1 = m ∨ -u.1 = m ∨ u.2 = m ∨ -u.2 = m := by
    have q := diagonalStep l
    rw [sqV] at i j
    omega
  rcases e with e|e|e|e
  · exact .inl ⟨_,i,e,endValid l,r⟩
  · exact .inr (.inl ⟨_,i,e,endValid l,r⟩)
  · exact .inr (.inr (.inl ⟨_,i,e,endValid l,r⟩))
  · exact .inr (.inr (.inr ⟨_,i,e,endValid l,r⟩))

theorem prodAnti {F G : Patch → ℝ} (a : Antitone F) (b : Antitone G)
    (r : ∀ A, 0 ≤ F A) (t : ∀ A, 0 ≤ G A) : Antitone (fun A => F A * G A) :=
  fun _ _ h => mul_le_mul (a h) (b h) (t _) (r _)

theorem fourOrder (hp : p ∈ Icc (0:ℝ) 1) (E : Patch) (F G H K : Patch → ℝ)
    (a : Antitone F) (b : Antitone G) (c : Antitone H) (d : Antitone K)
    (i : ∀ A, 0 ≤ F A) (j : ∀ A, 0 ≤ G A) (k : ∀ A, 0 ≤ H A) (l : ∀ A, 0 ≤ K A) :
    av p E F * av p E G * (av p E H * av p E K) ≤ av p E (fun A => F A*G A*(H A*K A)) :=
  (mul_le_mul (avOrder hp a b E) (avOrder hp c d E)
    (mul_nonneg (avPos hp k) (avPos hp l)) (avPos hp fun A => mul_nonneg (i A) (j A))).trans
    (avOrder hp (prodAnti a b i j) (prodAnti c d k l) E)

theorem sideBound (hp : p ∈ Icc (0:ℝ) 1) (h : m ≤ n)
    (a : failure s p (squareV m) (squareV n) < (1/8:ℝ)^4) :
    let M := fun f => av p (squareE (n+1)) (missed s m n f)
    M (fun z => z.1) ≤ 1/8 ∧ M (fun z => -z.1) ≤ 1/8 ∧
    M (fun z => z.2) ≤ 1/8 ∧ M (fun z => -z.2) ≤ 1/8 := by
  intro M
  have r : M (fun z => z.1) = M (fun z => -z.2) := spinMean s p m n (fun z => z.1)
  have t : M (fun z => -z.2) = M (fun z => -z.1) := spinMean s p m n (fun z => -z.2)
  have u : M (fun z => z.2) = M (fun z => z.1) := spinMean s p m n (fun z => z.2)
  have j : M (fun z => z.1) ^ 4 ≤ failure s p (squareV m) (squareV n) := by
    calc
      _ = M (fun z => z.1) * M (fun z => -z.1) * (M (fun z => z.2)*M (fun z => -z.2)) := by
        rw [u,← t,← r];ring
      _ ≤ _ := fourOrder hp _ _ _ _ _ (sideMono _ _ _ _) (sideMono _ _ _ _)
        (sideMono _ _ _ _) (sideMono _ _ _ _) (fun _ => (bitRange _).1)
        (fun _ => (bitRange _).1) (fun _ => (bitRange _).1) (fun _ => (bitRange _).1)
      _ ≤ _ := by
        rw [← trapLaw p _ sqInc]
        apply avMono hp
        intro A _
        dsimp only [missed]
        rw [← bitMul,← bitMul,← bitMul]
        exact bitLe fun b x i f => by have := fourChoices h i f;tauto
  have e : M (fun z => z.1) ≤ 1/8 := by
    by_contra! v
    exact (j.trans_lt a).not_ge (pow_le_pow_left₀ (by norm_num) v.le 4)
  rw [u,← t,← r]
  exact ⟨e,e,e,e⟩

end
end TurmiteLean.Redraw.Probability.Bias
