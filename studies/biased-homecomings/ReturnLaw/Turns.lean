import Rate.Reverse
import Rate.Local
open Real Filter
open scoped Topology
namespace Biased
noncomputable section

open TurmiteLean.Redraw.Probability.Rate

/-- One site, with the exterior fixed. The common scale includes the
probability of reaching the site. The two booleans record return routes. -/
def pair (a b t v : ℝ) : Prop :=
  ∃ (r l : Bool) (w : ℝ),
    t = (w*a*visits l)*visits r - (w*b*visits r)*visits l ∧
    v = (w*a*visits l)*visits r + (w*b*visits r)*visits l

theorem localTurn {a b t v : ℝ} (norm : a+b=1) (row : pair a b t v) :
    t = (a-b)*v := by
  obtain ⟨r,l,w,rfl,rfl⟩ := row
  linear_combination -w * visits l * visits r * (a-b) * norm

/-- The sum over three possible exterior types, plus misses.
Only the conditional total weights of those types are needed. -/
def account (a b m L : ℝ) : Prop :=
  ∃ (t v : ℕ → Fin 4 → ℝ),
    (∀ i j, pair a b (t i j) (v i j)) ∧
    HasSum (fun i => ∑ j, t i j) (2*m) ∧
    HasSum (fun i => ∑ j, v i j) (L/2)

theorem turnTotal {a b m L : ℝ} (norm : a+b=1) (ledger : account a b m L) :
    (a-b)*L = 4*m := by
  obtain ⟨t,v,rows,turns,reads⟩ := ledger
  have h : HasSum (fun i => ∑ j, t i j) ((a-b)*(L/2)) := by
    convert reads.mul_left (a-b) using 1
    funext i
    simp only [Finset.mul_sum, fun j => localTurn norm (rows i j)]
  linarith [turns.unique h]

theorem exactMean {a b m L : ℝ} (norm : a+b=1) (hb : b<a)
    (ledger : account a b m L) : L = 4*m/(a-b) := by
  apply (eq_div_iff (sub_pos.mpr hb).ne').2
  rw [mul_comm, turnTotal norm ledger]

/-- A biased free-letter switch. A distinct pair involving a closed loop
agrees in half the labelings. -/
theorem switchOdds (a b u v : ℝ) (d c e f : Bool)
    (flux : u*b * freeChance d c = v*a * freeChance e f) :
    u*b = v*a * (if d && c then 2 else 1) / (if e && f then 2 else 1) :=
  fairOdds d c e f flux

/-- Cancelling every restoring switch in a loop toggle. -/
theorem restore {a b : ℝ} (ha : 0<a) (hb : 0<b) (n : ℕ) :
    (a/b)^n*(b/a)^n = 1 := by
  rw [← mul_pow, show a/b*(b/a)=1 by field_simp,one_pow]

theorem singleTrade (old w letter : ℝ) :
    old * (letter*w) = (old*letter)*w := mul_assoc _ _ _ |>.symm

theorem bondParameter {a b : ℝ} (ha : 0<a) (hb : 0<b) (bias : b<a) :
    (2*b/a)/(1+2*b/a) < 2/3 := by
  rw [div_lt_iff₀ (by positivity)]
  field_simp
  linarith

/-- The return probabilities for the two arcs of a pair agree if the
finite projected tables can be produced in both directions. -/
theorem recordReversal {P Q : ℝ} (hp : 0≤P) (hq : 0≤Q)
    (pq : tables P Q) (qp : tables Q P) : P = Q :=
  reversal hp hq pq qp
end
end Biased
