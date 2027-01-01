import Bias.Contract
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {p q : ℝ} {E T A B S U : Patch} {s : Rotor} {x y z u w c e : Cell}

theorem avMap (p : ℝ) (E : Patch) (f : Cell ≃ Cell) (F : Patch → ℝ) :
    av p (E.image f) F = av p E (fun A => F (A.image f)) := by
  induction E using Finset.induction_on generalizing F with
  | empty => simp [av,atomWt]
  | @insert e E h ih =>
    rw [Finset.image_insert,avInsert p (by simpa [f.injective.eq_iff] using h : f e ∉ E.image f),
      avInsert p h,ih,ih]
    simp only [Finset.image_insert]

theorem avFlip (p : ℝ) (E : Patch) (F : Patch → ℝ) :
    av p E (fun A => F (E \ A)) = av (1-p) E F := by
  induction E using Finset.induction_on generalizing F with
  | empty => simp [av,atomWt]
  | @insert e E h ih =>
    rw [avInsert p h,avInsert (1-p) h,← ih F,← ih (fun A => F (insert e A)),
      sub_sub_cancel,add_comm]
    congr 2
    · refine avEq p fun A a => congrArg F ?_
      ext c
      simp only [Finset.mem_sdiff,Finset.mem_insert]
      grind
    · refine avEq p fun A a => congrArg F ?_
      have n : e ∉ A := fun m => h (a m)
      ext c
      simp only [Finset.mem_sdiff,Finset.mem_insert]
      grind

structure Warp (s t : Rotor) where
  pt : Cell ≃ Cell
  tileMap : Cell ≃ Cell
  edge : ∀ c x y, link t (tileMap c) (pt x) (pt y) ↔ link s c x y

variable {t : Rotor}

def unwarp (r : Warp s t) : Warp t s :=
  ⟨r.pt.symm,r.tileMap.symm,fun c x y => by
    simpa using (r.edge (r.tileMap.symm c) (r.pt.symm x) (r.pt.symm y)).symm⟩

theorem warpNet (r : Warp s t) (a : Net s A x y) :
    Net t (A.image r.tileMap) (r.pt x) (r.pt y) := by
  induction a with
  | self => exact .self
  | step _ m l ih => exact .step ih (Finset.mem_image_of_mem _ m) ((r.edge _ _ _).mpr l)

theorem warpNear (r : Warp s t) (S : Patch) :
    incident t (S.image r.pt) = (incident s S).image r.tileMap ∧
    internal t (S.image r.pt) = (internal s S).image r.tileMap := by
  constructor <;> ext d <;> obtain ⟨c,rfl⟩ := r.tileMap.surjective d
  · have b := (r.edge c _ _).mpr (show link s c (lo s c) (hi s c) from .inl ⟨rfl,rfl⟩)
    rw [nearLink b]
    simp [nearEnd]
  · have b := (r.edge c _ _).mpr (show link s c (lo s c) (hi s c) from .inl ⟨rfl,rfl⟩)
    rw [inLink b]
    simp [bothEnds]

theorem warpOutlet (r : Warp s t) (o : outlet s S x c A) :
    outlet t (S.image r.pt) (r.pt x) (r.tileMap c) (A.image r.tileMap) := by
  obtain ⟨u,a,w,b,l,h⟩ := o
  exact ⟨_,Finset.mem_image_of_mem _ a,r.pt w,by simpa using b,
    (r.edge _ _ _).mpr l,warpNet r h⟩

theorem warpToll (r : Warp s t) (S : Patch) (x : Cell) (p : ℝ) :
    toll t p (S.image r.pt) (r.pt x) = toll s p S x := by
  rw [toll,(warpNear r S).2,avMap,toll]
  refine avEq p fun A _ => ?_
  rw [outlets,(warpNear r S).1,Finset.sum_image r.tileMap.injective.injOn]
  refine Finset.sum_congr rfl fun c _ => congrArg bit (propext ⟨?_,warpOutlet r⟩)
  intro a
  simpa [unwarp,Finset.image_image,Function.comp_def] using warpOutlet (unwarp r) a

end
end TurmiteLean.Redraw.Probability.Bias
