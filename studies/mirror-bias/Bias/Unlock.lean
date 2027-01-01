import Bias.Arrival
import Locks.Quick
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


def pinned (c : Cell) (x : Mask) := c ∈ x.image Prod.fst

theorem pinFits {f : Tiles} {c x} (a : f ∈ fits x) (i : pinned c x) :
    (c,f c) ∈ x := by
  obtain ⟨⟨p,z⟩,m,e⟩ := Finset.mem_image.mp i
  change p = c at e
  subst p
  rw [show f c = z from a _ m]
  exact m

theorem pinChange {x y f c} (e : f ∈ event x y) (h : pinned c y) (a : ¬pinned c x) :
    Hit f c :=
  hitOfChange e.2 (Finset.mem_symmDiff.mpr (.inr
    ⟨pinFits (matching e) h,fun m => a (Finset.mem_image_of_mem _ m)⟩))

/-- A hit on an old lock releases it, including far from home. -/
theorem unlock {x y f c} (k : AnyKey v x) (e : f ∈ event x y) (h : Hit f c)
    (a : pinned c x) : ¬pinned c y := by
  obtain ⟨_,l,m⟩ := k
  obtain ⟨d,u,p,b⟩ := hitLocal h
  obtain ⟨t,g,j,w⟩ := local_up e.2
  obtain ⟨r,i,C⟩ := realize (x:=x ∪ (d ∪ t)) (f:=f)
    (by
      intro q hq
      simp only [Finset.mem_union] at hq
      exact hq.elim (m.1 _) (fun o => o.elim (u _) (g _)))
    (by
      intro q hq
      simp only [Finset.mem_union] at hq
      exact hq.elim (e.1 _) (fun o => o.elim (p _) (j _)))
  have R : r ∈ event x y :=
    ⟨fun _ z => i _ (Finset.mem_union_left _ z),
      w r (fun _ z => i _ (Finset.mem_union_right _ (Finset.mem_union_right _ z)))⟩
  obtain ⟨n,N,U⟩ := b r (fun _ z => i _ (Finset.mem_union_right _ (Finset.mem_union_left _ z)))
  let q := follow r home n
  have top : 0 ≤ q.1.2 := U n le_rfl
  have hq : OnContour r q := ⟨n,rfl⟩
  change q.1 = c at N
  subst c
  have lq := (m.2 r R.1 q (proper_follow r n) top).2.mp (pinFits R.1 a)
  have no : ¬ OnContour r (flip q) := fun o =>
    lq ((lit m R.1 C hq (.inl top)).trans (lit m R.1 C o (.inl top)).symm)
  obtain ⟨_,z,A⟩ := arc_counts C.closed C.sym
  rw [z.unique R.2] at A
  have H := (A q.1 (r q.1)).mpr ⟨top,rfl,by
    rw [passes_two r (show Proper q from proper_follow r n),ind_true hq,ind_false no]⟩
  intro py
  exact (Finset.mem_symmDiff.mp H).elim (fun g => g.2 (pinFits (matching R) py))
    (fun g => g.2 (pinFits R.1 a))

end
end TurmiteLean.Redraw.Probability.Bias
