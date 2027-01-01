import Bias.Subcritical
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


abbrev EventP := Patch → Prop
def inc (P : EventP) := ∀ ⦃A B : Patch⦄, A ⊆ B → P A → P B
def liftAt (P : EventP) (e : Cell) : EventP := fun A => P (insert e A)
def prob (p : ℝ) (E : Patch) (P : EventP) := av p E (fun A => Bias.bit (P A))

def apart (P R : EventP) : EventP := fun A =>
  ∃ B ⊆ A, ∃ C ⊆ A, Disjoint B C ∧ P B ∧ R C

variable {P R : EventP}

theorem apartInc (P R : EventP) : inc (apart P R) := by
  rintro _ _ h ⟨B,b,C,c,d,i,j⟩
  exact ⟨B,b.trans h,C,c.trans h,d,i,j⟩

theorem liftInc (h : inc P) (e : Cell) : inc (liftAt P e) :=
  fun _ _ d => h (Finset.insert_subset_insert e d)

theorem deleteEdge (l : inc P) (R : EventP) (e : Cell) (A : Patch) (h : apart P R (insert e A)) :
    apart (liftAt P e) R A ∨ apart P (liftAt R e) A := by
  obtain ⟨B,b,C,c,d,i,j⟩ := h
  have del {D : Patch} (u : D ⊆ insert e A) : D.erase e ⊆ A :=
    fun x k => (Finset.mem_insert.mp (u (Finset.mem_erase.mp k).2)).resolve_left
      (Finset.mem_erase.mp k).1
  have sub {D : Patch} (u : D ⊆ insert e A) (l : e ∉ D) : D ⊆ A := by
    simpa only [Finset.erase_eq_of_notMem l] using del u
  by_cases k : e ∈ B
  · exact .inl ⟨_,del b,C,sub c (Finset.disjoint_left.mp d k),
      Disjoint.mono_left (Finset.erase_subset _ _) d,by rwa [liftAt,Finset.insert_erase k],j⟩
  by_cases a : e ∈ C
  · exact .inr ⟨B,sub b k,_,del c,
      Disjoint.mono_right (Finset.erase_subset _ _) d,i,by rwa [liftAt,Finset.insert_erase a]⟩
  exact .inl ⟨B,sub b k,C,sub c a,d,l (Finset.subset_insert _ _) i,j⟩

theorem overlap (l : inc P) (r : inc R) (A : Patch) (e : Cell) :
    Bias.bit (apart P R (insert e A)) ≤
    Bias.bit (apart (liftAt P e) R A) + Bias.bit (apart P (liftAt R e) A)
      - Bias.bit (apart P R A) := by
  have u : apart P R A → apart (liftAt P e) R A ∧ apart P (liftAt R e) A := by
    rintro ⟨B,b,C,c,d,i,j⟩
    exact ⟨⟨B,b,C,c,d,l (Finset.subset_insert _ _) i,j⟩,
      ⟨B,b,C,c,d,i,r (Finset.subset_insert _ _) j⟩⟩
  have v := deleteEdge l R e A
  unfold Bias.bit
  split_ifs <;> first | norm_num1;done | tauto

theorem liftProb (hp : p ∈ Icc (0:ℝ) 1) (l : inc P) (E : Patch) (e : Cell) :
    prob p E P ≤ prob p E (liftAt P e) :=
  avMono hp fun _ _ => bitLe (l (Finset.subset_insert _ _))

theorem probStep (h : e ∉ E) (P : EventP) (p : ℝ) :
    prob p (insert e E) P = (1-p)*prob p E P + p*prob p E (liftAt P e) :=
  avInsert p h _

/-- Disjoint occurrence for increasing events, in the range needed here. -/
theorem disjointBound (hp : 0 ≤ p) (h : p ≤ 1/2) (l : inc P) (r : inc R) (E : Patch) :
    prob p E (apart P R) ≤ prob p E P * prob p E R := by
  have a : p ∈ Icc (0:ℝ) 1 := ⟨hp,by linarith⟩
  induction E using Finset.induction_on generalizing P R with
  | empty =>
    have z : apart P R ∅ → P ∅ ∧ R ∅ := by
      rintro ⟨B,b,C,c,d,i,j⟩
      exact ⟨l b i,r c j⟩
    simpa [prob,av,atomWt,bitMul] using bitLe z
  | @insert e E m ih =>
    have u : prob p E (liftAt (apart P R) e) ≤
        prob p E (apart (liftAt P e) R) + prob p E (apart P (liftAt R e)) - prob p E (apart P R) := by
      unfold prob
      rw [← avAdd,← avSub]
      exact avMono a fun A _ => overlap l r A e
    rw [probStep m,probStep m,probStep m]
    have x := mul_le_mul_of_nonneg_left (ih l r) (by linarith : 0 ≤ 1-2*p)
    have y := mul_le_mul_of_nonneg_left (ih (liftInc l e) r) hp
    have z := mul_le_mul_of_nonneg_left (ih l (liftInc r e)) hp
    have b := mul_nonneg (sq_nonneg p) (mul_nonneg (sub_nonneg.mpr (liftProb a l E e))
      (sub_nonneg.mpr (liftProb a r E e)))
    linarith only [x,y,z,b,mul_le_mul_of_nonneg_left u hp]

def copies (P : EventP) : ℕ → EventP
  | 0 => fun _ => True
  | k+1 => apart P (copies P k)

theorem copiesBound (hp : 0 ≤ p) (h : p ≤ 1/2) (l : inc P) (E : Patch) (k : ℕ) :
    prob p E (copies P k) ≤ (prob p E P)^k := by
  induction k with
  | zero =>
    simp only [prob,copies,pow_zero]
    exact avUnit ⟨hp,by linarith⟩ (fun _ => (bitRange _).2)
  | succ k ih =>
    have c : inc (copies P k) := by
      cases k
      · exact fun _ _ _ _ => trivial
      · exact apartInc _ _
    rw [copies,pow_succ']
    exact (disjointBound hp h l c E).trans (mul_le_mul_of_nonneg_left ih
      (avPos ⟨hp,by linarith⟩ fun _ => (bitRange _).1))

end
end TurmiteLean.Redraw.Probability.Phase
