import Bias.Zigzag
import Bias.Flux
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

def FluxRule (A : Patch) (x y : Cell) (F : Cell → ℤ) :=
  ∀ d ∉ A, ∀ u w, link .left d u w → w.2 = u.2+1 →
    F w - F u = atRow w x - atRow w y

theorem dualAlong (h : SidePair m x y) (p : 0 < m) {F : Cell → ℤ} (g : FluxRule A x y F)
    (d : Disjoint B A) (r : Disjoint B (squareE m)) (t : Net .left B a b) :
    F a - referenceFlux m x y a = F b - referenceFlux m x y b := by
  induction t with
  | self => rfl
  | step _ c l ih =>
    have v := Finset.disjoint_left.mp d c
    have z := Finset.disjoint_left.mp r c
    rcases (diagonalStep l).2 with u|u
    · have := exteriorJump h p l u z
      have := g _ v _ _ l u
      omega
    · have := exteriorJump h p (revBond l) u z
      have := g _ v _ _ (revBond l) u
      omega

theorem innerJump (h : SidePair m x y) {F : Cell → ℤ} (g : FluxRule A x y F)
    (r : Disjoint A (squareE m)) (l : link .left d a b)
    (i : panel ((m:ℤ)-1) m a) (j : panel ((m:ℤ)-1) m b) (w : b.2 = a.2+1) :
    F b - F a = level b.2 y.2 - level a.2 y.2 := by
  have n : d ∉ A := Finset.disjoint_right.mp r ((sqLink l).mpr (by
    simp only [panel,sqV] at *;omega))
  have k := g d n a b l w
  have p := levelStep w y.2
  obtain ⟨_,_,u,v,_,_⟩ := h
  unfold atRow at k
  unfold panel at j
  omega

theorem dualBarrier (h : SidePair m x y) (p : 2 ≤ m) (mn : m ≤ n)
    (i : a ∈ squareV m) (j : b ∈ squareV m) (u : a.2 = -(m:ℤ)) (v : b.2 = (m:ℤ))
    (sa : rising .left a) (sb : rising .left b)
    (e : A ⊆ squareE n) (r : Disjoint A (squareE m))
    (d : Disjoint B A) (z : Disjoint B (squareE m))
    (a₁ : farNet .left (squareV n) a B) (a₂ : farNet .left (squareV n) b B) :
    ¬Net .right A x y := by
  intro t
  obtain ⟨F,f,g⟩ := pathFlux e t
  have out (w) (q : farNet .left (squareV n) w B) : F w = referenceFlux m x y w := by
    obtain ⟨c,b₁,b₂⟩ := q
    have k := dualAlong h (by omega) g d z b₂
    rw [f c b₁,outsideSector h mn b₁] at k
    omega
  have ia : panel ((m:ℤ)-1) m a := by
    simp [rising,sqV,panel] at sa i ⊢
    omega
  have jb : panel ((m:ℤ)-1) m b := by
    simp [rising,sqV,panel] at sb j ⊢
    omega
  have e₁ := out a a₁
  have e₂ := out b a₂
  have w : F b - level b.2 y.2 = F a - level a.2 y.2 := by
    refine zigzag (P:=fun c => F c - level c.2 y.2 = F a - level a.2 y.2)
      (by omega) (by omega) ?_ ia jb sa sb rfl
    intro c k l mc mk q z
    rcases (diagonalStep q).2 with y₁|y₁
    · have := innerJump h g r q mc mk y₁
      omega
    · have := innerJump h g r (revBond q) mk mc y₁
      omega
  unfold panel at ia jb
  unfold referenceFlux level at e₁ e₂
  unfold level at w
  omega

end
end TurmiteLean.Redraw.Probability.Bias
