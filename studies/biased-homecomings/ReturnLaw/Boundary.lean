import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Real Filter
open scoped Topology
namespace Biased
noncomputable section

variable {Ω : Type}

/-- First n cuts have all failed. -/
def failed (cut : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  {ω | ∀ j < n, ω ∉ cut j}

/-- The low-edge cost is paid at each of K steps. -/
theorem closeLow (c : ℝ) (hc : 0 ≤ c) (w : ℕ → ℝ) (mass : ℝ)
    (high : mass/2 ≤ w 0) (K : ℕ)
    (step : ∀ j < K, c * w j ≤ w (j+1)) :
    (c^K/2)*mass ≤ w K := by
  induction K with
  | zero => simpa using (show 1/2*mass ≤ w 0 by linarith)
  | succ n ih =>
    rw [pow_succ]
    calc
      _ = c * ((c^n/2)*mass) := by ring
      _ ≤ c*w n := mul_le_mul_of_nonneg_left (ih (fun i hi => step i (by omega))) hc
      _ ≤ _ := step n (by omega)

/-- Finite probability content. Only finite additivity is used. -/
def content (P : Set Ω → ℝ) : Prop :=
  P Set.univ = 1 ∧ (∀ A B, A ⊆ B → P A ≤ P B) ∧
  (∀ A B, P (A ∪ B) ≤ P A + P B) ∧
  ∀ A B, P (A ∩ B) + P (A \ B) = P A

/-- Conditional lower bounds, expressed without division by the mass
of earlier failures. No independence of the strips is required. -/
def protectedCuts (P : Set Ω → ℝ) (cut : ℕ → Set Ω) (η : ℝ) (n : ℕ) : Prop :=
  ∀ j < n, η * P (failed cut j) ≤ P (failed cut j ∩ cut j)

theorem block (P : Set Ω → ℝ) (hp : content P) (cut : ℕ → Set Ω)
    {η : ℝ} (he : η ≤ 1) (n : ℕ) (ok : protectedCuts P cut η n) :
    P (failed cut n) ≤ (1-η)^n := by
  induction n with
  | zero => simp [failed, hp.1]
  | succ n ih =>
    have eq : failed cut (n+1) = failed cut n \ cut n := by
      ext ω
      change (∀ j < n+1, ω ∉ cut j) ↔ (∀ j < n, ω ∉ cut j) ∧ ω ∉ cut n
      exact Nat.forall_lt_succ_right
    rw [eq, pow_succ]
    have h := mul_le_mul_of_nonneg_right
      (ih (fun i hi => ok i (by omega))) (sub_nonneg.mpr he)
    linarith [hp.2.2.2 (failed cut n) (cut n), ok n (by omega)]

/-- The hitting probability at the radii with n available strips per side. -/
theorem barrier (P : Set Ω → ℝ) (hp : content P)
    (left right : ℕ → Set Ω) (high hit : Set Ω) {η : ℝ}
    (he : η ≤ 1) (n : ℕ)
    (l : protectedCuts P left η n) (r : protectedCuts P right η n)
    (path : hit ⊆ high ∪ (failed left n ∪ failed right n)) :
    P hit ≤ P high + 2*(1-η)^n := by
  apply (hp.2.1 _ _ path).trans
  apply (hp.2.2.1 _ _).trans
  linarith [hp.2.2.1 (failed left n) (failed right n),
    block P hp left he n l, block P hp right he n r]

theorem decay (C q η : ℝ) (q0 : 0≤q) (q1 : q<1) (ep : 0<η) (e1 : η≤1) :
    Tendsto (fun n : ℕ => C*((n:ℝ)^2*q^n) + 2*(1-η)^n) atTop (𝓝 0) := by
  have t := (tendsto_pow_const_mul_const_pow_of_lt_one 2 q0 q1).const_mul C
  have s := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr e1)
    (show 1-η<1 by linarith)).const_mul (2:ℝ)
  simpa only [mul_zero, add_zero] using t.add s

/-- The two limiting cylinder probabilities coincide if they are
sandwiched by the ordered exploration coupling in every large box. -/
theorem uniqueCylinder {A B C q η : ℝ} (q0 : 0≤q) (q1 : q<1)
    (ep : 0<η) (e1 : η≤1)
    (boxes : ∀ᶠ n : ℕ in atTop, ∃ (Ω : Type) (P : Set Ω → ℝ)
      (l r : ℕ → Set Ω) (high hit : Set Ω), content P ∧
      protectedCuts P l η n ∧ protectedCuts P r η n ∧
      hit ⊆ high ∪ (failed l n ∪ failed r n) ∧
      P high ≤ C*((n:ℝ)^2*q^n) ∧ |A-B| ≤ P hit) : A = B := by
  have h : |A-B| ≤ 0 := by
    apply ge_of_tendsto (decay C q η q0 q1 ep e1)
    filter_upwards [boxes] with n hn
    obtain ⟨U,P,l,r,H,E,hp,hl,hr,path,hHigh,hh⟩ := hn
    exact hh.trans ((barrier P hp l r H E e1 n hl hr path).trans
      (add_le_add_left hHigh _))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
end
end Biased
