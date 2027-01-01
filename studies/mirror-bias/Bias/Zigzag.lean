import Bias.Rays
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {p q : ℝ} {E T A B S U : Patch} {s : Rotor} {x y z u w c e : Cell}
variable {m n : ℕ} {i j : ℤ} {a b d : Cell}

theorem makeLink (a : rising s x) (i : y.1 = x.1+1 ∨ x.1 = y.1+1)
    (j : y.2 = x.2+1 ∨ x.2 = y.2+1) : link s (tileBetween x y) x y := by
  cases s <;> simp [link,hi,lo,rising,tileBetween,Prod.ext_iff] at a ⊢ <;> split <;> simp <;> omega

def toward (M a b : ℤ) := if a < b ∨ (a = b ∧ a < M) then a+1 else a-1

theorem towardAxis {M a b : ℤ} (p : 0 < M) (i : -M ≤ a ∧ a ≤ M) (j : -M ≤ b ∧ b ≤ M) :
    (-M ≤ toward M a b ∧ toward M a b ≤ M) ∧
    (toward M a b = a+1 ∨ a = toward M a b+1) ∧
    (a = b ∨ (toward M a b - b).natAbs < (a-b).natAbs) ∧
    (a ≠ b ∨ (toward M a b - b).natAbs = 1) := by
  unfold toward;split <;> omega

def panel (i j : ℤ) (z : Cell) := (-i ≤ z.1 ∧ z.1 ≤ i) ∧ (-j ≤ z.2 ∧ z.2 ≤ j)

theorem zigzag {P : Cell → Prop} (pi : 0 < i) (pj : 0 < j)
    (edge : ∀ a b c, panel i j a → panel i j b → link s c a b → P a → P b)
    (a : panel i j x) (b : panel i j y) (r : rising s x) (t : rising s y)
    (v : P x) : P y := by
  suffices ∀ k : ℕ, ∀ w : Cell, panel i j w → rising s w →
      (w.1-x.1).natAbs ≤ k → (w.2-x.2).natAbs ≤ k → P w from
    this _ y b t (le_max_left _ _) (le_max_right _ _)
  intro k
  induction k with
  | zero =>
    intro w _ _ h g
    rwa [show w = x by ext <;> omega]
  | succ k ih =>
    intro w h g r₁ r₂
    by_cases eq : w = x
    · rwa [eq]
    obtain ⟨q,l,f,o⟩ := towardAxis pi h.1 a.1
    obtain ⟨u,n,m,z⟩ := towardAxis pj h.2 a.2
    let d := (toward i w.1 x.1,toward j w.2 x.2)
    have e : link s (tileBetween w d) w d := makeLink g l n
    have dP : panel i j d := ⟨q,u⟩
    refine edge d w _ dP h (revBond e) (ih d dP (endValid (revBond e)) ?_ ?_)
    all_goals
      dsimp only [d]
      simp only [rising,Prod.ext_iff] at g r eq
      omega

theorem allInside (p : 0 < m) (a : x ∈ squareV m) (b : y ∈ squareV m)
    (r : rising s x) (t : rising s y) : Net s (squareE m) x y := by
  have w (z : Cell) : panel m m z ↔ z ∈ squareV m := by simp [panel,sqV,and_assoc]
  exact zigzag (P:=Net s (squareE m) x) (by omega : (0:ℤ) < m) (by omega : (0:ℤ) < m)
    (fun _ _ _ d e l j => .step j ((sqLink l).mpr ⟨(w _).mp d,(w _).mp e⟩) l)
    ((w _).mpr a) ((w _).mpr b) r t .self

end
end TurmiteLean.Redraw.Probability.Bias
