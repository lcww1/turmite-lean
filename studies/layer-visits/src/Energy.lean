import Exterior

/-!
At any restart of a uniform phase the nonhome faces still have the
parity used by Miller's local window theorem. Retain the *end* weights
from his site clock. Long stretches away from the home face must incur
a net loss on the sites actually read, even with infinite initial stock.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.Uniform
open Ant hiding norm
open Window
open Debit

def away : Set P := {(0,0)}ᶜ
variable (p : Fin 5)

theorem away_fine (s : ℕ) [DecidablePred (· ∈ away)] :
    Fine (fun f => decide (f ∈ away)) (viewOf (walk (world p) s)) := by
  induction s with
  | zero =>
    exact fine_of _ (pose p) (Set.disjoint_left.mpr fun _ a b => a (off p b))
  | succ s ih =>
    rw [walk, ← act_step _ s]
    unfold act
    split
    · exact ih.spin
    · exact ih.jump

def beforeMass (w : World) (n : ℕ) :=
  ∑ z ∈ sitesRead w n, weight (w.v z)
def afterMass (w : World) (n : ℕ) :=
  ∑ z ∈ sitesRead w n, weight ((walk w n).v z)

theorem total_clock (w : World) (n : ℕ) :
    5*(∑ z ∈ sitesRead w n, turnsOf w n z) + afterMass w n =
    2*n + beforeMass w n := by
  have count : (∑ z ∈ sitesRead w n, readsOf w n z) = n := by
    have c := Finset.card_eq_sum_card_fiberwise (s := Finset.range n) (t := sitesRead w n)
      (f := fun t => (walk w t).p) (fun _ ht => Finset.mem_image_of_mem _ ht)
    rw [Finset.card_range] at c
    exact c.symm
  unfold beforeMass afterMass
  conv_rhs => lhs; rhs; rw [← count]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => site_clock w n z

open scoped Classical in
theorem charge (w : World) (n : ℕ) :
    cost (hit fun f => decide (f ∈ away)) (reads w n) ≤ ∑ z ∈ sitesRead w n, turnsOf w n z := by
  rw [cost_card]
  refine le_trans (Finset.card_le_card (Finset.monotone_filter_right (Finset.range n)
    (show ∀ t ∈ Finset.range n, Touches away (walk w t).p ∧ 3 ≤ phase (walk w t) →
      3 ≤ phase (walk w t) from fun _ _ h => h.2))) ?_
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (walk w t).p) (t := sitesRead w n)]
  · refine Finset.sum_le_sum fun z _ => ?_
    unfold turnsOf
    rw [Finset.filter_filter]
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => ⟨h.2,h.1⟩)
  · exact fun t ht => Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht).1

theorem rolling (s n : ℕ) :
    let w := walk (world p) s
    2*n + 49 * afterMass w n ≤ 100 * windowTime {(0,0)} w n + 49 * beforeMass w n + 700 := by
  classical
  let w := walk (world p) s
  have a := local_window w n (pose_walk (pose p) s) _ (away_fine p s)
  rw [← time_card] at a
  have b := charge w n
  have d := total_clock w n
  have g : windowTime {(0,0)} w n + windowTime away w n = n := windowTime_compl {(0,0)} w n
  change 2*n + 49 * afterMass w n ≤ 100 * windowTime {(0,0)} w n + 49 * beforeMass w n + 700
  omega

theorem absence_loss (s n : ℕ) (no : windowTime {(0,0)} (walk (world p) s) n = 0) :
    2*n + 49 * afterMass (walk (world p) s) n ≤ 49 * beforeMass (walk (world p) s) n + 700 := by
  have := rolling p s n
  dsimp only at this
  omega

theorem absence_area (s n : ℕ) (no : windowTime {(0,0)} (walk (world p) s) n = 0) :
    n ≤ 147 * (sitesRead (walk (world p) s) n).card + 350 := by
  have c := absence_loss p s n no
  have b (w : World) : beforeMass w n ≤ (sitesRead w n).card * 6 := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z _ => ?_
    have h := weight_le (w.v z)
    split at h <;> omega
  have := b (walk (world p) s)
  omega

end TurmiteLean.Highways.Uniform
