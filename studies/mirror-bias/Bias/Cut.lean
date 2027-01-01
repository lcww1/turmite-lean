import Bias.Joint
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

def OddPort (x : Mask) := Up x ∧ ∃ i, ∀ y r, r ∈ event x y → Loop r → OnContour r (exitPort i)

theorem onePort {x y} (k : Locks.Good v x) (t : kernel v x y ≠ 0) : OddPort y := by
  obtain ⟨u,l,a,h⟩ := k
  obtain ⟨r,b,C⟩ := lift_arc a.1 u t
  have m := update a b C
  obtain ⟨i,hi,_⟩ := C.midpoint
  refine ⟨m.1,i,?_⟩
  intro z s c D
  obtain ⟨j,hj,_⟩ := D.midpoint
  have d := lit m c.1 D (D.only_exit.mpr hj) (.inr ⟨j,rfl⟩)
  have hr : OnContour r (exitPort j) := by
    by_contra miss
    rw [Paired.mark,ind_false miss,Nat.add_zero,h.2,Paired.mark,
      ind_true (show OnContour r home from ⟨0,rfl⟩)] at d
    have := h.1
    omega
  have eq : i = j := congrArg (fun p : Position => p.1.1) (hi.symm.trans (C.only_exit.mp hr))
  exact eq.symm ▸ D.only_exit.mpr hj

theorem awayOrigin {r : Tiles} (C : Loop r) {j} (p : 0 < j) (t : j < period r)
    (miss : ¬ OnContour r (flip home)) : (follow r home j).1 ≠ (0,0) := by
  intro e
  have u := proper_follow r j
  have h : follow r home j = home ∨ follow r home j = flip home := by
    generalize follow r home j = a at *
    obtain ⟨c,z⟩ := a
    change c = (0,0) at e
    subst c
    cases z <;> simp_all [Proper,home,EvenDilation.flip];rfl
  rcases h with h|h
  · have a := C.closed.distinct t (show 0 < period r from C.closed.positive)
      (show follow r home j = follow r home 0 from h)
    omega
  exact miss ⟨j,h⟩

/-- Only the upper bound on the singleton choices is needed. If both
were single they would reach disjoint ports, impossible at an odd date. -/
theorem cut {x y z : Mask} (k : OddPort x) (h : (0,0) ∉ x.image Prod.fst)
    {f g} (a : f ∈ event x y) (b : g ∈ event x z)
    (sw : f (0,0) ≠ g (0,0)) (same : ∀ i, i ≠ (0,0) → f i = g i) :
    (0,0) ∉ y.image Prod.fst ∨ (0,0) ∉ z.image Prod.fst := by
  obtain ⟨u,i,j⟩ := k
  obtain ⟨r,s,C,D,e,d,hr,hs,_,_,v⟩ := joint u a b (0,0) (by simp) same
  rw [← homeTwice C e h,← homeTwice D d h]
  by_contra! neg
  have init : ¬OnContour r (next s home) := by
    rw [next_other_letter r s home (by change s (0,0) ≠ r (0,0);rwa [hs,hr,ne_comm]),
      C.closed.on_next]
    exact neg.1
  have no (n : ℕ) (hn : 0 < n) (le : n ≤ period s/2) :
      ¬OnContour r (follow s home n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases g : n=0
      · subst n;exact init
      have w := v _ (firstHalf D.closed D.sym (show n < period s/2 by omega))
        (awayOrigin D (by omega) (by omega) neg.2)
      have eq : next s (follow s home n) = next r (follow s home n) := by simp [next,w]
      rw [follow,eq,C.closed.on_next]
      exact ih (by omega) (by omega)
  have z1 := D.only_exit.mp (j _ _ d D)
  have pos : 0 < period s/2 := by
    obtain ⟨_,_,m⟩ := D.midpoint
    omega
  exact no _ pos le_rfl (z1.symm ▸ j _ _ e C)

end
end TurmiteLean.Redraw.Probability.Bias
