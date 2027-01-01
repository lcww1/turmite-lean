import Bias.Laps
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


def freshHit (x : Mask) (c : Cell) (f : Tiles) := Hit (board x f) c ∧ ¬pinned c x

theorem freshM (x : Mask) (c : Cell) : MeasurableSet {f | freshHit x c f} := by
  by_cases h : pinned c x
  · simp [freshHit,h]
  simp only [freshHit,h,not_false_eq_true,and_true]
  exact (boardM x) (hitMeas c)

theorem firstOnly {r s : Tiles} {c} (eq : ∀ b, b ≠ c → s b = r b)
    (h : Hit r c) : Hit s c := by
  let P := fun j => (follow r home j).1 = c ∧ ∀ i ≤ j, 0 ≤ (follow r home i).1.2
  have e : ∃ j, P j := h
  let j := Nat.find e
  have m : P j := Nat.find_spec e
  have g := track (r:=r) (s:=s) (j:=j) (fun i hi => eq _ (fun t =>
    Nat.find_min e hi ⟨t,fun k hk => m.2 k (by omega)⟩))
  exact ⟨j,by rw [g j le_rfl,m.1],fun i hi => by rw [g i hi];exact m.2 i hi⟩

theorem avoid {r s : Tiles} {c} (eq : ∀ b, b ≠ c → s b = r b)
    (h : ¬Hit r c) (d : Cell) (u : Hit r d) : Hit s d := by
  obtain ⟨j,e,p⟩ := u
  have g := track (r:=r) (s:=s) (j:=j) (fun i hi => eq _ (fun t =>
    h ⟨i,t,fun k hk => p k (by omega)⟩))
  exact ⟨j,by rw [g j le_rfl,e],fun i hi => by rw [g i hi];exact p i hi⟩

theorem unexposed {x : Mask} {c : Cell} {f g : Tiles} (eq : ∀ b, b ≠ c → g b = f b)
    (h : ¬freshHit x c f) (d : Cell) : freshHit x d g ↔ freshHit x d f := by
  by_cases p : pinned c x
  · have e : board x g = board x f := by
      funext i
      by_cases t : i=c
      · subst i;unfold pinned at p;simp [board,force,weave,p]
      simp [board,force,weave,eq i t]
    simp only [freshHit,e]
  have m (b) (t : b ≠ c) : board x g b = board x f b := by simp [board,force,weave,eq b t]
  have u : ¬Hit (board x f) c := fun a => h ⟨a,p⟩
  have z := fun b t => (m b t).symm
  have w : ¬Hit (board x g) c := fun a => u (firstOnly z a)
  exact and_congr ⟨avoid z w d,avoid m u d⟩ Iff.rfl

def multiplier (Y : Rotor → ℝ) (x : Mask) (T : Finset Cell) (c : Cell) (f : Tiles) :=
  if c ∈ T ∨ freshHit x c f then Y (f c) else 1

def gain (Y : Rotor → ℝ) (x : Mask) (S T : Finset Cell) (f : Tiles) :=
  ∏ c ∈ S, multiplier Y x T c f

theorem gainM (Y : Rotor → ℝ) (x : Mask) (S T : Finset Cell) :
    Measurable (gain Y x S T) := by
  unfold gain
  refine Finset.measurable_fun_prod _ fun c _ => ?_
  unfold multiplier
  by_cases p : c ∈ T
  · simp only [p,true_or,ite_true];exact (Measurable.of_discrete (f:=Y)).comp (measurable_pi_apply c)
  simp only [p,false_or]
  exact Measurable.ite (freshM x c) ((Measurable.of_discrete (f:=Y)).comp (measurable_pi_apply c))
    measurable_const

theorem gainB {Y : Rotor → ℝ} {B : ℝ} (b : 1 ≤ B) (bd : ∀ z, Y z ∈ Icc (0:ℝ) B)
    (x : Mask) (S T : Finset Cell) (f : Tiles) : gain Y x S T f ∈ Icc (0:ℝ) (B^S.card) := by
  have t (c) : multiplier Y x T c f ∈ Icc (0:ℝ) B := by
    unfold multiplier;split
    · exact bd _
    · exact ⟨zero_le_one,b⟩
  exact ⟨Finset.prod_nonneg fun c _ => (t c).1,
    (Finset.prod_le_prod₀ (fun c _ => (t c).1) (fun c _ => (t c).2)).trans (by simp)⟩

end
end TurmiteLean.Redraw.Probability.Bias
