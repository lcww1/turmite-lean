import Locks
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}

open scoped symmDiff
open Paired

def held (z : Rotor) (x : Mask) : ℝ := if ((0,0),z) ∈ x then 1 else 0
def free (x : Mask) : ℝ := if (0,0) ∈ x.image Prod.fst then 0 else 1
def chance (v : Word) (z : Rotor) := (mass v {z}).toReal

theorem held01 (z : Rotor) : UnitF (held z) := by intro x;unfold held;split <;>simp
theorem free01 : UnitF free := by intro x;unfold free;split <;>simp

theorem released {x y} (k : AnyKey v x) (t : kernel v x y ≠ 0)
    (i : (0,0) ∈ x.image Prod.fst) : (0,0) ∉ y.image Prod.fst := by
  obtain ⟨w,l,m⟩ := k
  obtain ⟨r,e,c⟩ := lift_arc m.1 w t
  have pin {s : Mask} (a : r ∈ fits s) (b : (0,0) ∈ s.image Prod.fst) :
      ((0,0),r (0,0)) ∈ s := by
    obtain ⟨⟨u,z⟩,h,p⟩ := Finset.mem_image.mp b
    change u = (0,0) at p
    subst u
    rw [show r (0,0) = z from a _ h]
    exact h
  have h := pin e.1 i
  have diff := (m.2 _ e.1 home proper_home (by simp [home])).2.mp h
  have no : ¬ OnContour r (flip home) := fun o =>
    diff (lit m e.1 c o (.inl (by simp [EvenDilation.flip,home]))).symm
  obtain ⟨z,b,d⟩ := arc_counts c.closed c.sym
  rw [b.unique e.2] at d
  have g := (d _ _).mpr (show 0 ≤ home.1.2 ∧ r home.1 = r home.1 ∧ _ from
    ⟨by simp [home],rfl,by rw [passes_two r proper_home,ind_true (show OnContour r home from ⟨0,rfl⟩),ind_false no]⟩)
  intro j
  exact (Finset.mem_symmDiff.mp g).elim (fun a => a.2 (pin (matching e) j)) (fun a => a.2 h)

theorem nextHeld (V : Both v) {x} (k : AnyKey v x) (z : Rotor) :
    P V (held z) x ≤ chance v z * free x := by
  by_cases p : (0,0) ∈ x.image Prod.fst
  · have h : held z =ᵐ[trans V x] fun _ => 0 := by
      apply ae_iff_of_countable.mpr
      intro y hy
      rw [atom] at hy
      exact ite_eq_right (fun i => released k hy p (Finset.mem_image_of_mem _ i))
    simp [P,integral_congr_ae h, free,p]
  have w := k.1
  obtain ⟨f,a⟩ := nonempty_of_measure_ne_zero w
  let A : Set Mask := {y | ((0,0),z) ∈ y}
  have eq : P V (held z) x = ((trans V x) A).toReal := by
    simpa [P,held,A,Set.indicator,measureReal_def] using
      (integral_indicator_one (μ := trans V x) (s:=A) A.to_countable.measurableSet)
  rw [eq,free,ite_eq_right p,mul_one]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  let U (y : Mask) := {g | Walk (force x f g) home (x ∆ y)}
  have dj : A.PairwiseDisjoint U := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun g l r => (disjoint_left.mp (disjoint_events x ne)
      (show force x f g ∈ event x i from ⟨forced a g,l⟩) ⟨forced a g,r⟩)
  have meas (y) : MeasurableSet (U y) :=
    ((weave_mp v (x.image Prod.fst)).measurable.comp
      (measurable_id.prodMk (measurable_const (a := f)))) (mWalk _)
  have m : trans V x A = ∑' y : A, trans V x {y.val} :=
    (tsum_measure_preimage_singleton (μ:=trans V x) (f:=id) A.to_countable
      (fun _ _ => measurableSet_singleton _)).symm
  rw [m]
  simp_rw [atom,← fresh_draw V a]
  rw [← measure_biUnion A.to_countable dj (fun i _ => meas i)]
  have s : weight v {((0,0),z)} = mass v {z} := by
    rw [product_weight v (f:=fun _ => z) (by intro d hd;rw [Finset.mem_singleton.mp hd])]
    simp
  rw [← s]
  apply measure_mono
  intro g hg
  obtain ⟨y,b,c⟩ := mem_iUnion₂.mp hg
  have h := matching (show force x f g ∈ event x y from ⟨forced a g,c⟩) ((0,0),z) b
  intro d hd
  rw [Finset.mem_singleton.mp hd]
  simpa [force,weave,p] using h

end
end TurmiteLean.Redraw.Probability.Bias
