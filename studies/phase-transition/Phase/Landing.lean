import Phase.Duration
import Paired.Span
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}


/-- Replace any finite upper trajectory by a symmetric eventually constant
board, preserving its trajectory through the downward step. -/
theorem realizeExit {X Y : Mask} (u : Up X) (a : f ∈ event X Y) :
    ∃ r ∈ event X Y, Circuit (follow r home) 0 (period r) r ∧
      spanOf f = period r / 2 ∧ path f (spanOf f) = path r (period r / 2) := by
  let D := (Finset.range (spanOf f)).image fun j => ((path f j).1,f (path f j).1)
  have endF := (validArc a.2).1
  obtain ⟨d,e,j,k⟩ := local_up a.2
  have up : Up (X ∪ d ∪ D) := by
    intro c hc
    rcases Finset.mem_union.mp hc with m|m
    · exact (Finset.mem_union.mp m).elim (u c) (e c)
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp m
    exact endF.top i (Finset.mem_range.mp h)
  have fit : f ∈ fits (X ∪ d ∪ D) := by
    intro c hc
    rcases Finset.mem_union.mp hc with m|m
    · exact (Finset.mem_union.mp m).elim (a.1 c) (j c)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    rfl
  obtain ⟨r,i,g⟩ := realize up fit
  have ar : r ∈ event X Y :=
    ⟨fun _ hx => i _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
      k _ (fun _ hd => i _ (Finset.mem_union_left _ (Finset.mem_union_right _ hd)))⟩
  have eq := track (r:=f) (s:=r) (j:=spanOf f) (fun j l =>
    i _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr l))))
  have d₁ : Ended r (spanOf f) := by
    constructor
    · intro n b
      unfold path;rw [eq n b.le];exact endF.top n b
    · unfold path;rw [eq _ le_rfl];exact endF.stop
  obtain ⟨j,z,_⟩ := g.midpoint
  have d₂ : Ended r (period r / 2) := ⟨fun _ h => firstHalf g.closed g.sym h,by
    unfold path;rw [z];simp [exitPort]⟩
  have le := (spanEq d₁).symm.trans (spanEq d₂)
  refine ⟨r,ar,g,le,?_⟩
  exact (eq _ le_rfl).symm.trans (congrArg (path r) le)

theorem portArc (h : Ended f n) {j : ℤ} (e : path f n = exitPort j) :
    Arc (directed f) 0 j := by
  have a (k : ℕ) (b : k ≤ n) : Ports.Path (directed f) (entry 0) k (path f k) := by
    induction k with
    | zero => exact .nil _
    | succ k ih =>
      have m : path f (k+1) = route (directed f) (path f k) :=
        (step_eq f (proper_follow f k)).symm
      rw [m]
      exact (ih (by omega)).cat (.cons (h.top k b) (.nil _))
  exact ⟨n,e ▸ a n le_rfl⟩

theorem shared {X Y : Mask} {g : Tiles} (a : f ∈ event ∅ X) (b : g ∈ event X Y) :
    ∃ j : ℤ, Arc (directed f) 0 j ∧ j.natAbs ≤ spanOf f ∧ j.natAbs ≤ spanOf g := by
  obtain ⟨r,c,d,u,v⟩ := realizeExit blank.1 a
  have key := Locks.update blank c d
  obtain ⟨t,h,l,i,_⟩ := realizeExit key.1 b
  obtain ⟨j,z,k⟩ := l.midpoint
  have o := lit key h.1 l (l.only_exit.mpr z) (.inr ⟨j,rfl⟩)
  have p : OnContour r (exitPort j) := by
    by_contra no
    simp [Paired.mark,ind_false no,ind_true (show OnContour r home from ⟨0,rfl⟩)] at o
  have m := d.only_exit.mp p
  have e : path f (spanOf f) = exitPort j := v.trans m
  have w := Paired.distance f (spanOf f)
  change (path f (spanOf f)).1.1.natAbs + (path f (spanOf f)).1.2.natAbs ≤ spanOf f at w
  rw [e] at w
  change j.natAbs + 1 ≤ spanOf f at w
  exact ⟨j,portArc (validArc a.2).1 e,by omega,by omega⟩

end
end TurmiteLean.Redraw.Probability.Phase
