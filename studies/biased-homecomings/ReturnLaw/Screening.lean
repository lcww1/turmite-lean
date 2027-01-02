import ReturnLaw.Law
open Real Filter
open scoped Topology
namespace Biased
noncomputable section

open Finset
variable {Ω : Type}

/-- For a strip after j failures, rows i are off-strip assignments
compatible with the failures. Masses need not be normalised.
bad i h bounds a high crossing at the h-th test location. -/
def fibers (P : Set Ω → ℝ) (cut : ℕ → Set Ω) (j K : ℕ) (c : ℝ) : Prop :=
  ∃ (N H : ℕ) (weight : Fin N → ℝ) (bad : Fin N → Fin H → ℝ)
      (good : Fin N → ℕ → ℝ),
    P (failed cut j) = ∑ i, weight i ∧
    P (failed cut j ∩ cut j) = ∑ i, good i K ∧
    ∀ i, (∑ h, bad i h) ≤ weight i/2 ∧
       weight i ≤ good i 0 + ∑ h, bad i h ∧
       ∀ k < K, c * good i k ≤ good i (k+1)

/-- Only one-site comparisons for the low gates and a union bound
in the off-strip fibers enter the repeated-cut estimate. -/
theorem conditionalCuts {P : Set Ω → ℝ} {cut : ℕ → Set Ω} {n K : ℕ}
    {c : ℝ} (hc : 0≤c) (data : ∀ j < n, fibers P cut j K c) :
    protectedCuts P cut (c^K/2) n := by
  intro j hj
  obtain ⟨N,H,w,b,g,allMass,success,rows⟩ := data j hj
  rw [allMass,success,mul_sum]
  apply sum_le_sum
  intro i _
  obtain ⟨small,total,step⟩ := rows i
  exact closeLow c hc (g i) (w i) (by linarith) K step

/-- The high path event, cut failures and exploration disagreement are
local finite-box hypotheses. Both laws only need a common coupling. -/
def window (A B C q c : ℝ) (K n : ℕ) : Prop :=
  ∃ (Ω : Type) (P : Set Ω → ℝ) (l r : ℕ → Set Ω)
    (high hit : Set Ω), content P ∧
    (∀ j < n, fibers P l j K c) ∧ (∀ j < n, fibers P r j K c) ∧
    hit ⊆ high ∪ (failed l n ∪ failed r n) ∧
    P high ≤ C*((n:ℝ)^2*q^n) ∧ |A-B| ≤ P hit

theorem sameWindow {A B C q c : ℝ} {K : ℕ}
    (q0 : 0≤q) (q1 : q<1) (cp : 0<c) (c1 : c≤1)
    (data : ∀ᶠ n in atTop, window A B C q c K n) :
    A = B := by
  have h := pow_le_one₀ cp.le c1 (n:=K)
  apply uniqueCylinder (C:=C) (η:=c^K/2) q0 q1 (by positivity) (by linarith)
  filter_upwards [data] with n d
  obtain ⟨U,P,l,r,H,E,p,L,R,path,high,gap⟩ := d
  exact ⟨U,P,l,r,H,E,p,conditionalCuts cp.le L,conditionalCuts cp.le R,path,high,gap⟩

/-- A countable code for terminating arcs. A particular code is a
cylinder event. Constants and starting scales can depend on that code. -/
def arcComparison (x y : ℝ) : Prop :=
  ∃ (C q c : ℝ) (K : ℕ), 0≤q ∧ q<1 ∧ 0<c ∧ c≤1 ∧
    ∀ᶠ n in atTop, window x y C q c K n

theorem arcEquality {x y : ℝ} (e : arcComparison x y) : x=y := by
  obtain ⟨C,q,c,K,p,s,t,u,h⟩ := e
  exact sameWindow p s t u h

/-- The possible limits of an observable have countable arc
decompositions. The reference weights are for one fixed candidate. -/
def witnessed {Z : Type*} (test : ℕ → Z → ℝ) (f : Z → ℝ) (m : ℝ) : Prop :=
  ∃ base score : ℕ → ℝ, HasSum (fun i => base i * score i) m ∧
    ∀ z, (∀ j, test j z ≤ 0) → ∃ w : ℕ → ℝ,
      HasSum (fun i => w i * score i) (f z) ∧ ∀ i, arcComparison (w i) (base i)

theorem squeezeFromWindows {Z : Type*} {test : ℕ → Z → ℝ} {f : Z → ℝ} {m : ℝ}
    (h : witnessed test f m) : signBoxes test f m := by
  obtain ⟨base,score,total,allRows⟩ := h
  intro ε he
  refine ⟨m,m,le_rfl,le_rfl,by linarith,?_⟩
  intro z pass
  obtain ⟨w,s,eq⟩ := allRows z pass
  have e : w = base := funext fun i => arcEquality (eq i)
  rw [e] at s
  simp [s.unique total]

/-- Conditional strong law from finite probabilities of exploration,
record limits, and the signed drift of the earlier paper. -/
theorem fromWindows {Z : Type*} [TopologicalSpace Z] [SeqCompactSpace Z]
    {d m : ℝ} (hd : 0<d) (D T : ℕ → ℝ) (H : ℕ → ℕ)
    (grow : Tendsto H atTop atTop)
    (long : ∀ k : ℕ, 4*(k:ℝ) ≤ T k)
    (finish : ∀ k, ∃ n : ℕ, T k=n ∧ H n=k)
    (drift : Tendsto (fun t => D (H t)/t) atTop (𝓝 (d/4)))
    (test : ℕ → Z → ℝ) (ct : ∀ j, Continuous (test j))
    (f : Z → ℝ) (cf : Continuous f)
    (data : witnessed test f m)
    (record : ℕ → Z)
    (sign : ∀ᶠ k in atTop, f (record k) = D k/k)
    (pass : ∀ j, Tendsto (fun k => test j (record k)) atTop (𝓝 0)) :
    d ≤ m ∧ Tendsto (fun t => (H t:ℝ)/t) atTop (𝓝 (d/(4*m))) ∧
    Tendsto (fun k => T k/k) atTop (𝓝 (4*m/d)) :=
  twoClocks hd D T H grow long finish drift test ct f cf
    (squeezeFromWindows data) record sign pass
end
end Biased
