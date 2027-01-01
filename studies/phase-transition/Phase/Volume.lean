import Phase.Price
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}


def moment (t : ℝ) (s : Rotor) (U Q A : Patch) := t^(reached s U Q A).card

theorem branch (hp : p ∈ Icc (0:ℝ) 1) (l : 1 < r) (j : 1 < t)
    (m : x ∈ S) (sz : S.card ≤ n) (b : (incident s S).card ≤ n)
    (sub : T ⊆ S)
    (ih : av p (E \ incident s T) (moment t s U (pending s E S T Q)) ≤
      r^(pending s E S T Q).card) :
    av p E (fun A => Bias.bit (component s S x A = T) * moment t s U (insert x Q) A) ≤
    av p E (fun A => Bias.bit (component s S x A = T) *
      (t^n*r^Q.card*(1+(r-1)*r^n*(price s S (component s S x A) : ℝ)))) := by
  let P := pending s E S T Q
  let G := fun A => Bias.bit (component s S x A = T)
  let F := moment t s U P
  have z : 0 < t := by linarith
  have d : 0 < r := by linarith
  have pos : 0 ≤ av p E G := avPos hp fun _ => (bitRange _).1
  have u : P.card ≤ Q.card + price s S T :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      (Finset.card_image_le.trans (priceLe sub s E)) _)
  have w : price s S T ≤ n := (Finset.card_filter_le _ _).trans b
  calc
    _ ≤ av p E (fun A => t^n * (G A * F (A \ incident s T))) := by
      apply avMono hp
      intro A a
      rw [mul_left_comm]
      by_cases e : component s S x A = T
      · apply mul_le_mul_of_nonneg_left _ (bitRange _).1
        unfold F moment
        rw [← pow_add]
        exact pow_le_pow_right₀ j.le ((Finset.card_le_card (explore m a e U Q)).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_le_card sub).trans sz) le_rfl)))
      · simp [G,Bias.bit,e]
    _ = t^n * (av p E G * av p (E \ incident s T) F) := by
      rw [avMul];unfold G;rw [factor m]
    _ ≤ t^n * (av p E G * (r^Q.card * (1+(r-1)*r^n*(price s S T:ℝ)))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih.trans ?_) pos) (by positivity)
      refine (pow_le_pow_right₀ l.le u).trans ?_
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (geometricBound l.le w) (by positivity)
    _ = _ := by
      rw [show t^n * (av p E G * (r^Q.card * (1+(r-1)*r^n*(price s S T:ℝ)))) =
          (t^n*r^Q.card*(1+(r-1)*r^n*(price s S T:ℝ))) * av p E G by ring,← avMul]
      apply avEq
      intro A _
      by_cases e : component s S x A = T <;> simp [G,e,Bias.bit,mul_comm]

theorem finiteVolume (hp : 0 ≤ p) (h : p < 1/2) :
    ∃ r t : ℝ, 1 < r ∧ 1 < t ∧ ∀ s U Q E, av p E (moment t s U Q) ≤ r^Q.card := by
  have a : p ∈ Icc (0:ℝ) 1 := ⟨hp,by linarith⟩
  obtain ⟨n,q,z,b,g⟩ := templates hp h
  obtain ⟨r,t,l,j,y⟩ := pickBases n z b
  refine ⟨r,t,l,j,?_⟩
  intro s U
  suffices ∀ k : ℕ, ∀ Q E : Patch, E.card + Q.card < k →
      av p E (moment t s U Q) ≤ r^Q.card from
    fun Q E => this _ Q E (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro Q E d;omega
  | succ k ih =>
    intro Q E d
    induction Q using Finset.induction_on with
    | empty =>
      have f : moment t s U ∅ = fun _ => 1 := by funext A;simp [moment,reached]
      simp [f,avConst]
    | @insert x Q hx _ =>
      obtain ⟨S,m,sz,c,e⟩ := g s x
      let C := component s S x
      let D := fun A => (price s S (C A):ℝ)
      let F := fun A => t^n*r^Q.card*(1+(r-1)*r^n*D A)
      have u : av p E (moment t s U (insert x Q)) ≤ av p E F := by
        rw [← avGroup p E S _ (compSub s S x) (moment t s U (insert x Q)),
            ← avGroup p E S _ (compSub s S x) F]
        refine Finset.sum_le_sum fun T aT => branch a l j m sz c (Finset.mem_powerset.mp aT) ?_
        exact ih _ _ (lt_of_lt_of_le (fuel hx s E S T) (Nat.le_of_lt_succ d))
      have v : av p E D ≤ q := (costMean a m E s).trans e
      refine u.trans ?_
      unfold F
      rw [avMul,avAdd,avConst,avMul,Finset.card_insert_of_notMem hx,pow_succ]
      have d₁ : 0 < t := by linarith
      have d₂ : 0 < r := by linarith
      calc
        _ ≤ t^n*r^Q.card*(1+(r-1)*r^n*q) := by gcongr
        _ = r^Q.card*(t^n*(1+(r-1)*r^n*q)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left y (by positivity)

end
end TurmiteLean.Redraw.Probability.Phase
