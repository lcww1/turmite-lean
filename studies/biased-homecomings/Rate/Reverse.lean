import Rate.Entropy
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
open Real Filter
open scoped Topology
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section

/-- A 4^-m code leaves a geometric tail, since there are at most 2^m arcs.
Here a finite nonnegative vector can be extended by zero at unused words. -/
theorem codeLayer (m : ℕ) (f : Fin (2^m) → ℝ)
    (h : ∀ i, f i ≤ 1) :
    (∑ i, f i * exp (-(m * log 4))) ≤ (1/2 : ℝ)^m := by
  have le := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_right (h i) (exp_pos (-(m * log 4))).le)
  apply le.trans
  rw [exp_neg, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 4)]
  simp only [one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,← inv_pow,← mul_pow]
  norm_num

/-- A codebook contains the total reverse marginal masses assigned to each
word of a given length, padded by zeros. -/
def codebook (m : ℕ) (f : Fin (2^m) → ℝ) : ℝ :=
  ∑ i, f i * exp (-(m * log 4))

def bills (len : ℕ → ℝ) (n : ℕ) (U V : ℝ) : Prop :=
  (∃ f : ℕ → ℝ, HasSum f U ∧ ∀ j, f j ≤ len (j+n)) ∧
  ∃ F : (m : ℕ) → Fin (2^m) → ℝ,
    (∀ m i, F m i ≤ 1) ∧ HasSum (fun j => codebook (j+n) (F (j+n))) V

theorem cheap (len : ℕ → ℝ) (hl : Summable len) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∀ U V, bills len n U V → U + V ≤ ε := by
  have geo : Summable (fun j : ℕ => (1/2:ℝ)^j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have small := (tendsto_sum_nat_add len).add
    (tendsto_sum_nat_add (fun j : ℕ => (1/2:ℝ)^j))
  rw [add_zero] at small
  obtain ⟨n,h⟩ := (small.eventually (gt_mem_nhds he)).exists
  refine ⟨n,?_⟩
  rintro U V ⟨⟨f,sf,hf⟩,F,b,s⟩
  have tail : Summable (fun j : ℕ => len (j+n)) := (summable_nat_add_iff n).mpr hl
  have u := hasSum_le hf sf tail.hasSum
  have g : Summable (fun j : ℕ => (1/2:ℝ)^(j+n)) :=
    (summable_nat_add_iff n).mpr geo
  have v := hasSum_le (fun j => codeLayer (j+n) _ (b (j+n))) s g.hasSum
  exact (add_le_add u v).trans (le_of_lt h)

/-- Rows are indexed by (projection, arc), padded by zero rows. Outside the
box set q=p and both selected masses a,z to zero. d is the change of potential.
b bounds the change of the log lock weight, k is the coding charge.
The last two HasSum bounds are the length tail and unused code mass. -/
def tables (P Q : ℝ) : Prop :=
  ∃ len : ℕ → ℝ, Summable len ∧ ∀ n : ℕ,
  ∃ (p q d a z u v : ℕ → ℝ) (U V : ℝ),
    HasSum (fun i => p i * d i) 0 ∧ HasSum (fun i => p i - q i) 0 ∧
    HasSum a P ∧ HasSum z Q ∧ HasSum u U ∧ HasSum v V ∧ bills len n U V ∧
    ∀ i, 0 ≤ p i ∧ 0 ≤ u i ∧ 0 ≤ v i ∧
      ((p i = q i * exp (d i) ∧ ((a i = p i ∧ z i = q i) ∨ (a i = 0 ∧ z i = 0))) ∨
       (q i = p i ∧ a i = 0 ∧ z i = 0 ∧
        ∃ x y b k : ℝ, p i ≤ x ∧ 0 < y ∧ log x - log y - b ≤ d i ∧
          p i * (b+k) ≤ u i ∧ y * exp (-k) ≤ v i))

theorem fluxLe {P Q : ℝ} (hq : 0 ≤ Q) (h : tables P Q) : P ≤ Q := by
  apply identify hq
  intro t ε pos
  obtain ⟨len,hl,proj⟩ := h
  obtain ⟨n,hn⟩ := cheap len hl pos
  obtain ⟨p,q,d,a,z,u,v,U,V,stat,mass,sel,rev,fu,fv,bnd,rows⟩ := proj n
  refine le_trans (entropyBound stat mass (fu.add fv) sel rev ?_ t) (hn U V bnd)
  intro i
  obtain ⟨hp,hu,hv,r⟩ := rows i
  refine ⟨add_nonneg hu hv, ?_⟩
  rcases r with r|⟨hq',ha,hz,x,y,b,k,hx,hy,drop,tu,tv⟩
  · exact Or.inl ⟨hp,r⟩
  refine Or.inr ⟨hq',ha,hz,?_⟩
  change -(u i + v i) ≤ _
  rcases hp.eq_or_lt with zero|pos'
  · rw [← zero,zero_mul]; linarith
  linarith [codeCost (k := k) pos' hx hy drop]

/-- Apply the same estimate to an event and to its image under the arc flip. -/
theorem reversal {P Q : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (a : tables P Q) (b : tables Q P) : P = Q :=
  le_antisymm (fluxLe hq a) (fluxLe hp b)


end
end TurmiteLean.Redraw.Probability.Rate

