import Bias.Footprint
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

theorem kept (s : Rotor) (n : ℕ) (x : Mask) (A : Finset Cell) (w : Weather) :
    A ⊆ footprint s n x A w := by
  induction n generalizing x A w with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    rw [footprint]
    exact Finset.subset_union_left.trans (ih _ _ _)

theorem tracked (V : Both v) (s : Rotor) (n : ℕ) (x : Mask) (k : AnyKey v x) :
    ∀ᵐ w ∂weather v, ∀ A c, 0 < countLaps c n x w →
      ∃ d : Side, 0 ≤ c.2 ∧ corner s (c,d) ∈ footprint s n x A w := by
  induction n generalizing x with
  | zero => simp [countLaps]
  | succ n ih =>
    have mp : MeasurePreserving (fun w : Weather => w 0) (weather v) (plane v) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => plane v) 0
    filter_upwards [mp.quasiMeasurePreserving.ae (actualLap V k).2,
      future v x ih] with w u t
    intro A c d
    rw [footprint]
    rw [countLaps] at d
    by_cases e : Hit (board x (w 0)) c
    · obtain ⟨j,l,rfl⟩ := hitIndex u.1.2 e
      refine ⟨(path (board x (w 0)) j).2,(validArc u.1.2).1.top j l,?_⟩
      exact kept _ _ _ _ _ (Finset.mem_union_right _ (arcMem s l.le))
    rw [ind_false e,zero_add] at d
    exact t u.2 _ _ d

theorem farCorner {R : ℕ} {c : Cell} (a : 0 ≤ c.2) (b : c ∉ rect R)
    (s : Rotor) (d : Side) : R ≤ taxicab (corner s (c,d)) := by
  simp only [rect,Finset.mem_product,Finset.mem_Icc] at b
  cases s <;> cases d <;> simp only [taxicab,Percolation.corner] <;> omega

theorem farWeight (V : Both v) (s : Rotor) (A : Finset Cell) {L : ℝ} (l : 1 < L)
    (n : ℕ) : ∀ᵐ w ∂weather v, ∀ R, w ∈ outside n R →
      L ^ R ≤ worth L (footprint s n ∅ A w) := by
  have k : AnyKey v ∅ := ⟨(home_good v).1,_,blank⟩
  filter_upwards [tracked V s n ∅ k] with w h
  rintro R ⟨x,y,u,b⟩
  obtain ⟨d,t,m⟩ := h A (x,y) u
  exact (pow_le_pow_right₀ l.le (farCorner t b s d)).trans
    (Finset.single_le_sum (f:=priceAt L) (fun _ _ => pricePos l _) m)

end
end TurmiteLean.Redraw.Probability.Bias
