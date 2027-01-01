import Phase.Disjoint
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


variable {P R : EventP} {G : Patch → ℝ}

/-- If the answer can still change by opening more bonds, there is
at least one as yet undecided bond whose inspection is justified. -/
def Tests (E : Patch) (P : EventP) (H : Cell → EventP) :=
  ∀ A ⊆ E, ∀ B ⊆ E, A ⊆ B → ¬P A → P B → ∃ e ∈ B, e ∉ A ∧ H e A

def blend (p : ℝ) (e : Cell) (G : Patch → ℝ) (A : Patch) :=
  (1-p)*G A + p*G (insert e A)

theorem blendMono (hp : p ∈ Icc (0:ℝ) 1) (m : Monotone G) (e : Cell) :
    Monotone (blend p e G) := by
  intro A B h
  exact add_le_add (mul_le_mul_of_nonneg_left (m h) (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (m (Finset.insert_subset_insert _ h)) hp.1)

theorem blendMean (p : ℝ) (e : Cell) (E : Patch) (G : Patch → ℝ) (a : e ∉ E) :
    av p E (blend p e G) = av p (insert e E) G := by
  unfold blend;rw [avAdd,avMul,avMul,avInsert p a]

theorem blendSlope (p : ℝ) (a : e ∉ E) (b : c ∈ E) (G : Patch → ℝ) :
    av p E (swing (blend p e G) c) = av p (insert e E) (swing G c) := by
  have n : c ≠ e := by rintro rfl; contradiction
  rw [← blendMean p e E _ a]
  apply avEq
  intro A _
  simp only [swing,blend,Finset.erase_insert_of_ne n.symm,Finset.insert_comm c e]
  ring

theorem pivot (p : ℝ) (a : e ∉ E) (G : Patch → ℝ) :
    av p (insert e E) (swing G e) = av p E (fun A => G (insert e A) - G A) := by
  rw [← blendMean p e E _ a]
  apply avEq
  intro A d
  have j : e ∉ A := fun i => a (d i)
  simp only [blend,swing,Finset.erase_eq_of_notMem j,Finset.erase_insert j,Finset.insert_idem]
  ring

def joint (p : ℝ) (E : Patch) (P : EventP) (G : Patch → ℝ) :=
  av p E (fun A => Bias.bit (P A) * G A)

theorem switchBound (hp : p ∈ Icc (0:ℝ) 1) (a : e ∉ E) (P : EventP) (m : Monotone G) :
    joint p (insert e E) P G ≤
      (1-p)*joint p E P (blend p e G) + p*joint p E (liftAt P e) (blend p e G) +
      p*(1-p)*av p (insert e E) (swing G e) := by
  unfold joint
  rw [pivot p a,← avMul,← avMul,← avMul,← avAdd,← avAdd,← blendMean p e E _ a]
  apply avMono hp
  intro A _
  have u : Bias.bit (P (insert e A)) - Bias.bit (P A) ≤ 1 :=
    sub_le_self _ (bitRange _).1 |>.trans (bitRange _).2
  have w := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (sub_nonneg.mpr (m (Finset.subset_insert e A))) u)
    (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
  dsimp only [liftAt,blend]
  linarith only [w]

theorem testsLeft {H : Cell → EventP} (t : Tests (insert e E) P H) :
    Tests E P H := fun A a B b => t A (a.trans (Finset.subset_insert _ _))
      B (b.trans (Finset.subset_insert _ _))

theorem testsRight {H : Cell → EventP} (t : Tests (insert e E) P H) :
    Tests E (liftAt P e) (fun c => liftAt (H c) e) := by
  intro A a B b h l r
  obtain ⟨c,j,k,w⟩ := t _ (Finset.insert_subset_insert e a) _ (Finset.insert_subset_insert e b)
    (Finset.insert_subset_insert e h) l r
  simp only [Finset.mem_insert,not_or] at j k
  exact ⟨c,j.resolve_left k.1,k.2,w⟩

theorem testCost (p : ℝ) (a : e ∉ E) (H : Cell → EventP) (G : Patch → ℝ) :
    (1-p)*(∑ c ∈ E, prob p E (H c)*av p E (swing (blend p e G) c)) +
    p*(∑ c ∈ E, prob p E (liftAt (H c) e)*av p E (swing (blend p e G) c)) =
    ∑ c ∈ E, prob p (insert e E) (H c)*av p (insert e E) (swing G c) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c b => by rw [blendSlope p a b,probStep a,add_mul,mul_assoc,mul_assoc]

end
end TurmiteLean.Redraw.Probability.Phase
