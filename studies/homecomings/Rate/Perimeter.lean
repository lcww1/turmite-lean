import Rate.Local
open Finset
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section

/-- Open a tile and keep its first incoming side fixed. 'back b' records
whether the continuation from the side selected by b comes back to the
other incoming side. Joining b gives that many passages. The unused
connection contributes a factor two exactly when it closes a loop. -/
def insidePair (back : Bool → Bool) (weight : ℝ) (b : Bool) : ℝ :=
  let turns := if b then visits (back b) else -visits (back b)
  weight * visits (back (!b)) * turns

theorem insideZero (back : Bool → Bool) (weight : ℝ) :
    insidePair back weight true + insidePair back weight false = 0 :=
  cancellation (back true) (back false) weight

/-- Data for n starts in one finite ensemble. l and r are in the sign
convention of the manuscript. In the interior, rows index (start, tile,
all other letters) with a first arrival. side and top bound the expected
departure counts on the two sides at each height and on the top. -/
def tally (n : ℕ) (s arm : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ (N : ℕ) (w : Fin N → ℝ) (back : Fin N → Bool → Bool)
    (outside dep top : ℝ) (side : ℕ → ℝ),
    2 * (∑ i ∈ range n, s i) =
      (∑ i, (insidePair (back i) (w i) true + insidePair (back i) (w i) false)) + outside ∧
    |outside| ≤ 8 * dep ∧
    dep ≤ (∑ j ∈ range n, side j) + top ∧
    (∀ j < n, side j ≤ C * arm j) ∧ top ≤ C * n * arm n

theorem perimeter {n : ℕ} {s arm : ℕ → ℝ} {C : ℝ} (d : tally n s arm C) :
    |∑ i ∈ range n, s i| ≤ 4*C * ((∑ j ∈ range n, arm j) + n * arm n) := by
  obtain ⟨N,w,back,out,dep,top,side,eq,cost,budget,bound,peak⟩ := d
  simp only [insideZero,sum_const_zero,zero_add] at eq
  have h : (∑ j ∈ range n, side j) ≤ C * ∑ j ∈ range n, arm j := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => bound i (mem_range.mp hi)
  rw [← eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at cost
  linarith

theorem bothSides {n : ℕ} {l r arm : ℕ → ℝ} {C : ℝ}
    (lo : tally n l arm C) (hi : tally n r arm C) :
    (∑ i ∈ range n, r i) - (∑ i ∈ range n, l i) ≤
      8*C * ((∑ j ∈ range n, arm j) + n * arm n) := by
  linarith [(abs_le.mp (perimeter lo)).1,(abs_le.mp (perimeter hi)).2]

/-- Opening odds for a missing L edge. The bulk wired comparison in a
ball uses a single bit W saying that its endpoints are wired-connected.
If two separate clusters hit the line, each must first hit the ball boundary. -/
def odds (joined bothLine : Bool) : ℝ :=
  if joined then 2 else if bothLine then 1 else 1/2

theorem wired {joined bothLine W : Bool}
    (path : joined = true → W = true) (touch : bothLine = true → W = true) :
    odds joined bothLine ≤ if W then (2 : ℝ) else 1/2 := by
  cases W <;> cases joined <;> cases bothLine <;> norm_num [odds] at *

end
end TurmiteLean.Redraw.Probability.Rate

