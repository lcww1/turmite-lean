import Bias.Bonds
import Bias.Russo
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

def bit (P : Prop) : ℝ := if P then 1 else 0

theorem bitLe {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  unfold bit;split <;> split <;> norm_num
  tauto

theorem bitRange (P : Prop) : bit P ∈ Icc (0:ℝ) 1 := by unfold bit;split <;> simp

theorem bitMul (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases a : P <;> simp [bit,a]

theorem avGroup (p : ℝ) (E U : Patch) (g : Patch → Patch)
    (h : ∀ A, g A ⊆ U) (F : Patch → ℝ) :
    (∑ S ∈ U.powerset, av p E (fun A => bit (g A = S) * F A)) = av p E F := by
  rw [← avSum p E U.powerset (fun S A => bit (g A = S) * F A)]
  exact avEq p fun A _ => by simp [bit,ite_mul,h A]

def outlet (s : Rotor) (S : Patch) (x c : Cell) (A : Patch) : Prop :=
  ∃ u ∈ S, ∃ w ∉ S, link s c u w ∧ Net s A x u

def outlets (s : Rotor) (S : Patch) (x : Cell) (A : Patch) :=
  ∑ c ∈ incident s S, bit (outlet s S x c A)

def toll (s : Rotor) (p : ℝ) (S : Patch) (x : Cell) :=
  av p (internal s S) (outlets s S x)

theorem tollMono (hp : 0 ≤ p) (hq : q ≤ 1) (pq : p ≤ q) :
    toll s p S x ≤ toll s q S x := by
  apply avRises hp hq pq
  intro A B ab
  refine Finset.sum_le_sum fun c _ => bitLe ?_
  rintro ⟨u,a,w,b,l,t⟩
  exact ⟨u,a,w,b,l,liftNet ab t⟩

theorem shelterSmall (s : Rotor) (U A : Patch) : shelter s U A ⊆ U :=
  Finset.filter_subset _ _

theorem stillSafe (a : shelter s U A = S) :
    shelter s U (A \ internal s S) = S := by
  subst S
  ext y
  rw [safeIff,safeIff]
  refine not_congr ⟨farGrow (Finset.sdiff_subset),?_⟩
  rintro ⟨z,b,t⟩
  refine ⟨z,b,reverseNet ?_⟩
  induction reverseNet t with
  | self => exact .self
  | step h m l ih =>
    refine .step (ih (reverseNet h)) (Finset.mem_sdiff.mpr ⟨m,?_⟩) l
    rw [inLink l,safeIff]
    exact fun u => u.1 ⟨z,b,reverseNet h⟩

theorem safeFill (h : shelter s U (A \ internal s S) = S) : shelter s U A = S := by
  have r : shelter s U A ⊆ S := by
    intro z m
    rw [← h,safeIff]
    exact fun g => safeIff.mp m (farGrow Finset.sdiff_subset g)
  refine Finset.Subset.antisymm r ?_
  have cl {c u w} (m : c ∈ A) (l : link s c u w) (i : u ∈ S) : w ∈ S := by
    by_contra b
    have j : c ∈ A \ internal s S := Finset.mem_sdiff.mpr ⟨m,by rw [inLink l];tauto⟩
    rw [← h,safeIff] at i b
    exact i (farAlong (.step .self j l) (not_not.mp b))
  intro x a
  rw [safeIff]
  rintro ⟨y,b,t⟩
  apply b
  have sub : S ⊆ U := h ▸ shelterSmall _ _ _
  apply sub
  clear b
  induction t with
  | self => exact a
  | step _ m l ih => exact cl m l ih

theorem safeFactor (p : ℝ) (h : internal s S ⊆ E) (F : Patch → ℝ) :
    av p E (fun A => bit (shelter s U A = S) * F (A ∩ internal s S)) =
    av p E (fun A => bit (shelter s U A = S)) * av p (internal s S) F := by
  have r (A : Patch) : (shelter s U A = S) = (shelter s U (A \ internal s S) = S) :=
    propext ⟨stillSafe,safeFill⟩
  exact (avEq p (fun A _ => congrArg (· * F (A ∩ internal s S)) (congrArg bit (r A)))).trans
    ((avIndep p h (fun A => bit (shelter s U A = S)) F).trans
      (congrArg (· * av p (internal s S) F) (avEq p fun A _ => congrArg bit (r A).symm)))

end
end TurmiteLean.Redraw.Probability.Bias
