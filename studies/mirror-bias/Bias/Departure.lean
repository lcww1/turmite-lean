import Bias.Budget
import Bias.Inside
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


def leaves (i : ℕ) (f : Tiles) := ∃ c, Hit f c ∧ c ∉ rect i

theorem inBox (i : ℕ) (x y : ℤ) : (x,y) ∈ rect i ↔ inside i x y := by
  simp [rect,inside,and_assoc]

theorem leavesMeas (i : ℕ) : MeasurableSet {f | leaves i f} := by
  have eq : {f | leaves i f} = ⋃ c : Cell, {f | Hit f c} ∩ {f | c ∉ rect i} := by
    ext f
    simp [leaves]
  rw [eq]
  exact MeasurableSet.iUnion fun c => (hitMeas c).inter (by
    by_cases h : c ∈ rect i <;> simp [h])

theorem firstExit {i : ℕ} {f : Tiles} (e : leaves i f) :
    ∃ j : ℕ, (follow f home (j+1)).1 ∉ rect i ∧
      (∀ k ≤ j, (follow f home k).1 ∈ rect i) ∧
      ∀ k ≤ j+1, 0 ≤ (follow f home k).1.2 := by
  obtain ⟨c,⟨m,u,h⟩,p⟩ := e
  have z : ∃ k, (follow f home k).1 ∉ rect i :=
    ⟨m,by rw [u];exact p⟩
  have a := Nat.find_spec z
  have b := Nat.find_min' z (show (follow f home m).1 ∉ rect i by rw [u];exact p)
  have l := fun k (hk : k < Nat.find z) => not_not.mp (Nat.find_min z hk)
  cases eq : Nat.find z with
  | zero =>
    rw [eq] at a
    exact (a (by simp [follow,home,rect]; omega)).elim
  | succ n =>
    rw [eq] at a b l
    exact ⟨n,a,fun k t => l k (by omega),fun k t => h k (by omega)⟩

/-- Reaching the exterior is decided by the interior turns alone. -/
theorem decidedInside {i : ℕ} {f g : Tiles} (r : ∀ c ∈ rect i, g c = f c)
    (e : leaves i f) : leaves i g := by
  obtain ⟨j,p,d,h⟩ := firstExit e
  have same := track (r:=f) (s:=g) (j:=j+1) (fun k b => r _ (d k (by omega)))
  exact ⟨_,⟨j+1,congrArg Prod.fst (same _ le_rfl),fun k b => by rw [same k b];exact h k b⟩,p⟩

theorem leaveRim {i : ℕ} {f : Tiles} (e : leaves i f) :
    ∃ c ∈ rim i, Hit f c := by
  obtain ⟨j,p,d,h⟩ := firstExit e
  refine ⟨_,?_,j,rfl,fun k b => h k (by omega)⟩
  have m := d j le_rfl
  have t := h (j+1) le_rfl
  rw [follow,next] at p t
  cases i with
  | zero => exact m
  | succ n =>
    refine Finset.mem_sdiff.mpr ⟨m,?_⟩
    intro l
    simp only [rect,Finset.mem_product,Finset.mem_Icc] at l p
    apply p
    generalize Parity.turn (f (follow f home j).1) (follow f home j).2 = s at t ⊢
    cases s <;> simp only [neighbour] at * <;> omega

def departures (i : ℕ) : ℕ → Mask → Weather → ℕ
  | 0,_,_ => 0
  | n+1,x,w => ind (leaves i (board x (w 0))) +
      departures i n (advance x (w 0)) (rest w)

def reserve (i : ℕ) (x : Mask) : ℝ := ∑ c ∈ rim i, (ind (pinned c x) : ℝ)

theorem crossingCost {i : ℕ} {x y : Mask} {g : Tiles} (k : AnyKey v x)
    (e : board x g ∈ event x y) :
    (ind (leaves i (board x g)) : ℝ) + reserve i y ≤
      (∑ c ∈ rim i, if freshHit x c g then (2:ℝ) else 0) + reserve i x := by
  have a : (ind (leaves i (board x g)) : ℝ) ≤
      ∑ c ∈ rim i, (ind (Hit (board x g) c) : ℝ) := by
    by_cases p : leaves i (board x g)
    · obtain ⟨c,l,u⟩ := leaveRim p
      rw [ind_true p,← ind_true u]
      exact Finset.single_le_sum (f:=fun c => (ind (Hit (board x g) c) : ℝ))
        (fun _ _ => by positivity) l
    rw [ind_false p,Nat.cast_zero]
    exact Finset.sum_nonneg fun _ _ => by positivity
  refine (add_le_add_left a _).trans ?_
  unfold reserve
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases t : Hit (board x g) c
  · by_cases u : pinned c x
    · rw [ind_true t,ind_true u,ind_false (unlock k e t u),ite_eq_right (fun h => h.2 u)]
      norm_num
    rw [ind_true t,ind_false u,ite_eq_left (show freshHit x c g from ⟨t,u⟩)]
    have m : (ind (pinned c y) : ℝ) ≤ 1 := by exact_mod_cast ind_le _
    norm_num
    linarith
  have r : ind (pinned c y) ≤ ind (pinned c x) :=
    ind_mono fun b => Classical.byContradiction fun m => t (pinChange e b m)
  rw [ind_false t,ite_eq_right (fun h => t h.1),Nat.cast_zero,zero_add,zero_add]
  exact_mod_cast r

theorem charged (V : Both v) (i n : ℕ) (x : Mask) (k : AnyKey v x) :
    ∀ᵐ w ∂weather v, (departures i n x w : ℝ) ≤ volume (rim i) n x w + reserve i x := by
  induction n generalizing x with
  | zero =>
    filter_upwards with w
    simp only [departures,volume,Nat.cast_zero,zero_add,reserve]
    exact Finset.sum_nonneg fun _ _ => by positivity
  | succ n ih =>
    have mp : MeasurePreserving (fun w : Weather => w 0) (weather v) (plane v) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => plane v) 0
    filter_upwards [mp.quasiMeasurePreserving.ae (actualLap V k).2,
      future v x ih] with w u t
    rw [departures,Nat.cast_add,volume]
    linarith [crossingCost (i:=i) k u.1,t u.2]

theorem departuresBound (V : Both v) (i n : ℕ) :
    ∀ᵐ w ∂weather v, (departures i n ∅ w : ℝ) ≤ volume (rim i) n ∅ w := by
  have k : AnyKey v ∅ := ⟨(home_good v).1,_,blank⟩
  have z : reserve i ∅ = 0 := Finset.sum_eq_zero fun c _ => by
    rw [ind_false (by simp [pinned] : ¬ pinned c ∅),Nat.cast_zero]
  simpa only [z,add_zero] using charged V i n ∅ k

end
end TurmiteLean.Redraw.Probability.Bias
