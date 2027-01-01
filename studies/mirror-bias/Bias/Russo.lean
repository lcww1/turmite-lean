import Bias.Coins
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {p q : ℝ} {E T : Patch} {F G : Patch → ℝ} {e : Cell}

def swing (F : Patch → ℝ) (e : Cell) (A : Patch) := F (insert e A) - F (A.erase e)
def slopeSum (p : ℝ) (E : Patch) (F : Patch → ℝ) := ∑ e ∈ E, av p E (swing F e)

theorem slopeInsert (p : ℝ) (h : e ∉ E) (F : Patch → ℝ) :
    slopeSum p (insert e E) F =
    av p E (fun A => F (insert e A)) - av p E F +
    ((1-p)*slopeSum p E F + p*slopeSum p E (fun A => F (insert e A))) := by
  unfold slopeSum
  rw [Finset.sum_insert h,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  · rw [avInsert p h]
    let H := fun A : Patch => F (insert e A) - F A
    have r (A) (a : A ⊆ E) : e ∉ A := fun m => h (a m)
    rw [avEq p (F:=swing F e) (G:=H) (fun A a => by simp [swing,r A a,H]),
      avEq p (F:=fun A => swing F e (insert e A)) (G:=H) (fun A a => by simp [swing,H,r A a])]
    dsimp [H]
    rw [avSub];ring
  · refine Finset.sum_congr rfl fun c hc => ?_
    have u : c ≠ e := by rintro rfl;contradiction
    rw [avInsert p h]
    simp only [swing,Finset.erase_insert_of_ne u.symm,Finset.insert_comm c e]
    rfl

theorem avDeriv (E : Patch) (F : Patch → ℝ) (p : ℝ) :
    HasDerivAt (fun q => av q E F) (slopeSum p E F) p := by
  induction E using Finset.induction_on generalizing F with
  | empty =>
    simpa [av,atomWt,slopeSum] using (hasDerivAt_const p (F ∅))
  | @insert e E h ih =>
    simp only [avInsert _ h,slopeInsert p h]
    have u := (((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id' p)).mul (ih F)).add
      ((hasDerivAt_id' p).mul (ih (fun A => F (insert e A))))
    convert u using 1
    simp only [Pi.sub_apply];ring

theorem avMvt (E : Patch) (F : Patch → ℝ) (h : p < q) :
    ∃ t ∈ Ioo p q, slopeSum t E F * (q-p) = av q E F - av p E F := by
  obtain ⟨c,r,u⟩ := exists_hasDerivAt_eq_slope (fun x => av x E F)
    (fun x => slopeSum x E F) h
    (fun x _ => (avDeriv E F x).continuousAt.continuousWithinAt)
    (fun x _ => avDeriv E F x)
  exact ⟨c,r,(eq_div_iff (sub_pos.mpr h).ne').mp u⟩

theorem avRises (hp : 0 ≤ p) (hq : q ≤ 1) (pq : p ≤ q) (m : Monotone F) (E : Patch) :
    av p E F ≤ av q E F := by
  rcases pq.eq_or_lt with rfl|lt
  · exact le_rfl
  obtain ⟨t,ht,r⟩ := avMvt E F lt
  have a : 0 ≤ slopeSum t E F := by
    refine Finset.sum_nonneg fun c _ => ?_
    rw [← avConst t E 0]
    exact avMono ⟨hp.trans ht.1.le,ht.2.le.trans hq⟩ fun A _ =>
      sub_nonneg.mpr (m ((Finset.erase_subset c A).trans (Finset.subset_insert _ _)))
  exact sub_nonneg.mp (r ▸ mul_nonneg a (sub_nonneg.mpr lt.le) : 0 ≤ av q E F - av p E F)

end
end TurmiteLean.Redraw.Probability.Bias
