import Home.Process

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Home
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports
noncomputable section
open Classical

/-- Home and its immediate neighbour both turn the same way. -/
def neighborX : Rotor → ℤ | .left => -1 | .right => 1
def pairMask (r : Rotor) : Mask := {((0,0),r),((neighborX r,0),r)}

theorem pair_ne (r : Rotor) : pairMask r ≠ ∅ := Finset.ne_empty_of_mem
  (show ((0,0),r) ∈ pairMask r by simp [pairMask])

theorem pair_weight (v : Word) (r : Rotor) :
    weight v (pairMask r) = (mass v {r})^2 := by
  have h : (fun _ => r : Cell → Rotor) ∈ fits (pairMask r) := by
    intro c hc
    simp [pairMask] at hc
    rcases hc with rfl|rfl <;> rfl
  rw [product_weight v h, Finset.prod_const]
  cases r <;> simp [pairMask,neighborX]

theorem single_arc {r : Rotor} {f : Tiles} (a : f ∈ fits (pairMask r)) :
    Walk f home (pairMask r) := by
  have h : f (0,0) = r := a ((0,0),r) (by simp [pairMask])
  have e : f (neighborX r,0) = r := a ((neighborX r,0),r) (by simp [pairMask])
  have k : next f home = ((neighborX r,0),Parity.turn r .north) := by
    cases r <;> simp [home,next,h,Parity.turn,Parity.turnLeft,Parity.turnRight,neighbour,neighborX]
  have m : next f ((neighborX r,0),Parity.turn r .north) = ((neighborX r,-1),.south) := by
    simp only [next,e]
    cases r <;> rfl
  have b := prepend k (by simp [home]) (prepend m (by simp) (.stop (by simp)))
  convert b using 1
  ext d
  simp [Finset.mem_symmDiff,pairMask,home,h,e]
  cases r <;> simp [neighborX] <;> grind

theorem two_joint (v : Word) (r : Rotor) :
    kernel v ∅ (pairMask r) * kernel v (pairMask r) ∅ = (mass v {r})^2 := by
  have eq : event (pairMask r) ∅ = fits (pairMask r) := by
    refine Set.Subset.antisymm (fun _ a => a.1) (fun f a => ⟨a,?_⟩)
    rw [show pairMask r ∆ ∅ = pairMask r by ext; simp [Finset.mem_symmDiff]]
    exact single_arc a
  have e := balance v ∅ (pairMask r)
  rw [weight_free,one_mul] at e
  rw [e,flux,eq]
  change weight v (pairMask r) * kernel v (pairMask r) ∅ = _
  rw [flux,eq]
  exact pair_weight _ _

def firstTwo : Set Stream := {w | visits 1 ∅ w = 0 ∧ visits 2 ∅ w = 1}
def quick (r : Rotor) := branch ∅ (pairMask r) {w | w 0 (pairMask r) = ∅}

theorem quick_meas (r : Rotor) : MeasurableSet (quick r) :=
  branch_meas _ _ ((measurable_pi_apply (X := fun _ : ℕ => Menu) 0) (first_meas _ _))

theorem quick_subset (r : Rotor) : quick r ⊆ firstTwo := by
  intro w h
  have a : w 0 ∅ = pairMask r := h.1
  have b : skip w 0 (pairMask r) = ∅ := h.2
  simp [firstTwo,visits,a,b,pair_ne]

theorem quick_mass {v : Word} (V : Both v) (r : Rotor) :
    law V (quick r) = (mass v {r})^2 := by
  have e := (measurePreserving_eval_infinitePi (fun _ : ℕ => menu V) 0).measure_preimage
    (first_meas (pairMask r) ∅).nullMeasurableSet
  rw [first_prob] at e
  unfold quick
  rw [factor V _ _ (B := {w | w 0 (pairMask r) = ∅}) ((measurable_pi_apply (X := fun _ : ℕ => Menu) 0) (first_meas (pairMask r) ∅))]
  have h : law V {w | w 0 (pairMask r) = ∅} = kernel v (pairMask r) ∅ := e
  rw [h,two_joint]

theorem first_reset_lower {v : Word} (V : Both v) :
    (mass v {Rotor.right})^2 + (mass v {Rotor.left})^2 ≤ law V firstTwo := by
  have d : Disjoint (quick .right) (quick .left) := by
    apply Set.disjoint_left.mpr
    intro w h b
    have e : pairMask .right = pairMask .left := h.1.symm.trans b.1
    have m : ((0,0),Rotor.right) ∈ pairMask .left := by rw [← e];simp [pairMask]
    simp [pairMask] at m
  rw [← quick_mass V, ← quick_mass V, ← measure_union d (quick_meas _)]
  exact measure_mono (Set.union_subset (quick_subset _) (quick_subset _))

end
end TurmiteLean.Redraw.Probability.Home
