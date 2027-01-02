import ReturnLaw.Law
import Rate.Perimeter
open Real Filter
open scoped Topology
namespace Biased
noncomputable section

open Finset
open TurmiteLean.Redraw.Probability.Rate

/-- A ball where a component cannot be marked unless it reaches the
ball boundary. Multiply the fair odds by the minority/majority ratio. -/
theorem biasedWiring {j l w : Bool} (p : j = true → w = true)
    (t : l = true → w = true) {a b : ℝ} (ha : 0<a) (hb : 0≤b) :
    b/a * odds j l ≤ b/a * (if w then 2 else 1/2) :=
  mul_le_mul_of_nonneg_left (wired p t) (by positivity)

/-- S = total expected signs, V = total expected interior reads.
Lengths n are comparable to 1/d. Constants absorb bounded row offsets. -/
theorem manyPorts {n : ℕ} {a b C m S V outside : ℝ} {α : ℕ → ℝ}
    (hn : 0 < (n:ℝ)) (norm : a+b=1) (bias : b<a)
    (scale : (a-b)*n ≤ 2)
    {ι : Type} [Fintype ι] (turn visits : ι → ℝ)
    (rows : ∀ i, pair a b (turn i) (visits i))
    (ports : n*m ≤ S) (total : 2*S = (∑ i, turn i) + outside)
    (readSum : ∑ i, visits i = V)
    (reads : V ≤ C*n*(∑ i ∈ range n, α i))
    (nonneg : 0 ≤ C*(∑ i ∈ range n, α i))
    (exc : outside ≤ 8*C*((∑ i ∈ range n, α i) + n*α n)) :
    m ≤ 5*C*((n:ℝ)⁻¹*∑ i ∈ range n, α i) + 4*C*α n := by
  have h : ∑ i, turn i = (a-b)*V := by
    rw [← readSum, Finset.mul_sum]
    exact sum_congr rfl fun i _ => localTurn norm (rows i)
  have v := mul_le_mul_of_nonneg_left reads (sub_pos.mpr bias).le
  have p := mul_le_mul_of_nonneg_right scale nonneg
  apply le_of_mul_le_mul_left _ hn
  rw [h] at total
  rw [show (n:ℝ) * (5*C*((n:ℝ)⁻¹*∑ i ∈ range n, α i) + 4*C*α n) =
        5*C*(∑ i ∈ range n, α i) + n*(4*C*α n) by field_simp]
  linarith

theorem vanishing {α m : ℕ → ℝ} {C : ℝ}
    (decay : Tendsto α atTop (𝓝 0)) (pos : ∀ᶠ n in atTop, 0<m n)
    (bound : ∀ᶠ n : ℕ in atTop,
      m n ≤ 5*C*((n:ℝ)⁻¹*∑ i ∈ range n, α i) + 4*C*α n) :
    Tendsto m atTop (𝓝 0) := by
  have upper := (decay.cesaro.const_mul (5*C)).add (decay.const_mul (4*C))
  simp only [mul_zero,add_zero] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds upper (pos.mono fun i hi => hi.le) bound

theorem gain {d m : ℕ → ℝ} (hd : ∀ᶠ i in atTop, 0<d i)
    (hm : ∀ᶠ i in atTop, 0<m i) (lim : Tendsto m atTop (𝓝 0)) :
    Tendsto (fun i => d i/(4*m i)/d i) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  have l := lim.const_mul (4*B)
  rw [mul_zero] at l
  filter_upwards [hd,hm,l.eventually (gt_mem_nhds zero_lt_one)] with i hp hq small
  rw [le_div_iff₀ hp, le_div_iff₀ (by positivity : 0<4*m i)]
  change 4*B*m i < 1 at small
  nlinarith [mul_lt_mul_of_pos_left small hp]

/-- Any positive envelope A for m gives r ≥ d/(4A). -/
theorem powerTransfer {d m A L : ℝ} (hm : 0<m) (bound : m≤A)
    (hl : 0≤L) (target : L*(4*A) ≤ d) : L ≤ d/(4*m) := by
  rw [le_div_iff₀ (by positivity : 0<4*m)]
  exact (mul_le_mul_of_nonneg_left (by linarith : 4*m ≤ 4*A) hl).trans target

theorem squeezeRate {X : Type*} [TopologicalSpace X] {x : X}
    {r : X → ℝ} (boxes : ∀ ε : ℝ, 0<ε → ∃ lo hi : X → ℝ,
      ContinuousAt lo x ∧ ContinuousAt hi x ∧
      (∀ᶠ y in 𝓝 x, lo y ≤ r y ∧ r y ≤ hi y) ∧ hi x-lo x < ε) :
    ContinuousAt r x := by
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε h
  obtain ⟨l,u,cl,cu,b,s⟩ := boxes ε h
  have base := b.self_of_nhds
  have lp := cl.eventually (lt_mem_nhds (show r x - ε < l x by linarith [base.2]))
  have up := cu.eventually (gt_mem_nhds (show u x < r x + ε by linarith [base.1]))
  filter_upwards [lp,up,b] with y low high bb
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [bb.1,bb.2]
end
end Biased
