import Phase.Returns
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

def boxV (j : ℕ) := squareV (2^j)
def boxE (s : Rotor) (j : ℕ) := incident s (boxV j)
def outTo (s : Rotor) (j k : ℕ) : EventP := fun A => ∃ a ∈ boxV j, farNet s (boxV k) a A

/-- A single-ratio, finite, fair crossing bound on the corner lattice. -/
def blockInput (s : Rotor) (q : ℝ) := ∀ k,
  prob (1/2) (boxE s (k+2)) (outTo s (k+1) (k+2)) ≤ q^2

theorem boxMono {j : ℕ} (a : j ≤ k) : boxV j ⊆ boxV k :=
  sqGrow (Nat.pow_le_pow_right (by decide) a)

theorem outwardInc (s j k) : inc (outTo s j k) := by
  rintro A B a ⟨c,d,e⟩;exact ⟨c,d,farGrow a e⟩

theorem outLocal (j k : ℕ) (A : Patch) (s : Rotor) :
    Bias.bit (outTo s j k (A ∩ boxE s k)) = Bias.bit (outTo s j k A) := by
  simp only [outTo,boxE,localFar (Finset.Subset.refl _)]

theorem cutOut {j : ℕ} (a : j ≤ k) (h : outTo s j (k+2) A) :
    outTo s j k A ∧ outTo s (k+1) (k+2) (A \ boxE s k) := by
  obtain ⟨x,m,y,l,t⟩ := h
  have b := boxMono (show k ≤ k+2 by omega)
  obtain ⟨c,_,u,hu,z,_,d,f⟩ := lastOutside t (boxMono a m) (fun e => l (b e))
  refine ⟨⟨x,m,y,fun e => l (b e),t⟩,z,?_,y,l,f⟩
  have i : c ∈ incident s (squareV (2^k)) := (nearLink d).mpr (.inl hu)
  have v := ((sqLink d).mp (sqInc i)).2
  exact sqGrow (by rw [pow_succ]; have := Nat.one_le_pow k 2 (by decide);omega) v

theorem crossProduct {j : ℕ} (a : j ≤ k) (hp : 0 ≤ p) (h : p ≤ 1/2) (g : blockInput s q) :
    prob p (boxE s (k+2)) (outTo s j (k+2)) ≤ prob p (boxE s k) (outTo s j k) * q^2 := by
  let E := boxE s (k+2)
  let P := outTo s j k
  let R := outTo s (k+1) (k+2)
  have u : p ∈ Icc (0:ℝ) 1 := ⟨hp,by linarith⟩
  have v : prob p E (outTo s j (k+2)) ≤ prob p E (apart P R) := by
    refine avMono u fun A _ => bitLe ?_
    intro d
    obtain ⟨⟨x,b,f⟩,e⟩ := cutOut a d
    exact ⟨A ∩ boxE s k,Finset.inter_subset_left,A \ boxE s k,Finset.sdiff_subset,
      Finset.disjoint_left.mpr fun _ m n => (Finset.mem_sdiff.mp n).2 (Finset.mem_inter.mp m).2,
      ⟨x,b,(localFar (Finset.Subset.refl _)).mpr f⟩,e⟩
  have i : prob p E P = prob p (boxE s k) P :=
    avIgnore p (nearGrow (boxMono (by omega))) _ (fun A => outLocal j k A s)
  have r : prob p E R ≤ prob (1/2) E R :=
    avRises hp (by norm_num) h (fun _ _ b => bitLe (outwardInc _ _ _ b)) E
  refine (v.trans (disjointBound hp h (outwardInc _ _ _) (outwardInc _ _ _) E)).trans ?_
  rw [i]
  exact mul_le_mul_of_nonneg_left (r.trans (g k)) (avPos u fun _ => (bitRange _).1)

theorem manyShells (hp : 0 ≤ p) (h : p ≤ 1/2) (l : 0 < q) (r : q < 1)
    (g : blockInput s q) (j n : ℕ) :
    prob p (boxE s (j+n)) (outTo s j (j+n)) ≤ q⁻¹ * q^n := by
  have le (k : ℕ) : prob p (boxE s k) (outTo s j k) ≤ 1 :=
    avUnit ⟨hp,by linarith⟩ fun _ => (bitRange _).2
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa using (le j).trans (one_le_inv₀ l |>.mpr r.le)
    | 1 => simpa [l.ne'] using le (j+1)
    | n+2 =>
      rw [← Nat.add_assoc,pow_add,← mul_assoc]
      exact (crossProduct (by omega) hp h g).trans
        (mul_le_mul_of_nonneg_right (ih n (by omega)) (sq_nonneg _))

theorem annulusLaw (h : chance v s ≤ 1/2) (l : 0 < q) (r : q < 1)
    (g : blockInput s q) : Annuli v s q⁻¹ q := by
  intro j n
  let E := boxE s (j+n)
  let P := outTo s j (j+n)
  have a : 0 ≤ chance v s := measureReal_nonneg
  have t : (plane v) (crossing s j n) ≤
      ∫⁻ f, ENNReal.ofReal (Bias.bit (P (selected s E f))) ∂bondLaw (mass v) := by
    rw [← lintegral_indicator_one (crossingM s j n)]
    apply lintegral_mono
    intro f
    by_cases m : f ∈ crossing s j n
    · rw [Set.indicator_of_mem m]
      obtain ⟨x,b,y,c,t⟩ := m
      obtain ⟨F,k⟩ := joinFinite t
      have u : farNet s (boxV (j+n)) x (selected s F f) := ⟨y,c,k⟩
      have w : selected s F f ∩ E ⊆ selected s E f := by
        intro z v
        obtain ⟨i,d⟩ := Finset.mem_inter.mp v
        exact Finset.mem_filter.mpr ⟨d,(Finset.mem_filter.mp i).2⟩
      have yes : P (selected s E f) :=
        ⟨x,b,farGrow w ((localFar (Finset.Subset.refl _)).mpr u)⟩
      simp [Bias.bit,yes]
    · rw [Set.indicator_of_notMem m];exact bot_le
  rw [finiteMean _ _ _ (fun A => Bias.bit (P A)) (fun _ => (bitRange _).1)] at t
  exact t.trans (ENNReal.ofReal_le_ofReal (manyShells a h l r g j n))

theorem consequence (V : Both v) (h : chance v s ≤ 1/2) (l : 0 < q) (r : q < 1)
    (g : blockInput s q) :
    (∃ η : ℝ, 0 < η ∧ ∀ k : ℕ,
      (∫⁻ w, ENNReal.ofReal ((elapsed k ∅ w : ℝ)^η) ∂weather v) < ∞) ∧
    ∃ L : ℕ, 1 < L ∧ ∀ᵐ w ∂weather v, ∀ᶠ n in atTop, elapsed (Nat.log L n) ∅ w ≤ n :=
  ⟨fractional V (by positivity) l.le r (annulusLaw h l r g),
   returns V (by positivity) l.le r (annulusLaw h l r g)⟩

end
end TurmiteLean.Redraw.Probability.Phase
