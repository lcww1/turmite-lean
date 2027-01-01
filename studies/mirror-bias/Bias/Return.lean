import Bias.Levy
import Bias.Pairing
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}
open Paired
open scoped symmDiff

def basic (V : Both v) (y : Mask) := if (0,0) ∈ y.image Prod.fst then predict V short y else 0

theorem halfReward (V : Both v) (B : Balanced v)
    {x} (k : Locks.Good v x) (e : (number x : ℤ)%2 = 0) :
    1 + P V free x / 4 ≤ predict V short x + predict V (credit V) x + (1-free x)/2 := by
  by_cases u : (0,0) ∈ x.image Prod.fst
  · rw [free,ite_eq_left u]
    obtain ⟨⟨c,z⟩,i,t⟩ := Finset.mem_image.mp u
    change c = (0,0) at t
    subst c
    have p := lockedCost V k e i
    rw [halfChance B] at p
    linarith [(upP V free01 x).2]
  have ok (z) : can x z := fun _ i => (u (Finset.mem_image_of_mem _ i)).elim
  have a (z) : chance v z ^ 2 ≤ (kernel v x (dest x z)).toReal := by
    have h := firstCost V k (ok z)
    rwa [ite_eq_right (show ((0,0),z) ∉ x from fun i => u (Finset.mem_image_of_mem _ i))] at h
  have t := distinct x (show Rotor.right ≠ Rotor.left by decide)
  have b := twoPoints V (sh01 x) x _ _ t
  have s (z) : short x (dest x z) = 1 := ite_eq_left ⟨z,rfl⟩
  rw [s,s,mul_one,mul_one] at b
  have h := (add_le_add (a .right) (a .left)).trans b
  have j : UnitF (basic V) := by
    intro y
    unfold basic
    split
    · exact upP V (sh01 y) y
    · simp
  have L (z) : basic V (dest x z) = predict V short (dest x z) := by
    have i : ((0,0),z) ∈ dest x z := Finset.mem_symmDiff.mpr (.inr
      ⟨by simp [pairMask],fun m => u (Finset.mem_image_of_mem _ m)⟩)
    exact ite_eq_left (Finset.mem_image_of_mem _ i)
  have J := twoPoints V j x _ _ t
  rw [L,L] at J
  have r := (add_le_add (gains V k (ok .right)) (gains V k (ok .left))).trans J
  have sum : P V (predict V short) x = P V (basic V) x + P V (bonus V) x := by
    unfold P
    rw [← integral_add (integr j) (integr (bonus01 V))]
    congr 1
    funext y
    by_cases l : (0,0) ∈ y.image Prod.fst <;>simp [basic,bonus,l]
  rw [halfChance B,halfChance B] at h r
  rw [gain_even V e,sum,free,ite_eq_right u,predict]
  linarith [extra V B k u]

end
end TurmiteLean.Redraw.Probability.Bias
