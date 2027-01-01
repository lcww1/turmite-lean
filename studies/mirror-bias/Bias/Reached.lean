import Bias.Sharp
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

def component (s : Rotor) (S : Patch) (x : Cell) (A : Patch) :=
  S.filter fun u => Net s (A ∩ internal s S) x u

theorem compSub (s : Rotor) (S : Patch) (x : Cell) (A : Patch) : component s S x A ⊆ S :=
  Finset.filter_subset _ _

theorem compHas (m : x ∈ S) : x ∈ component s S x A :=
  Finset.mem_filter.mpr ⟨m,.self⟩

theorem compEq (m : x ∈ S) (a : component s S x A = T)
    (h : A ∩ incident s T = B ∩ incident s T) : component s S x B = T := by
  subst T
  have r {u c w} (t : u ∈ component s S x A) (d : c ∈ internal s S) (l : link s c u w) :
      (c ∈ A ↔ c ∈ B) ∧ (c ∈ A → w ∈ component s S x A) := by
    have o : c ∈ incident s (component s S x A) := (nearLink l).mpr (.inl t)
    have i := Finset.ext_iff.mp h c
    simp only [Finset.mem_inter,o,and_true] at i
    exact ⟨i,fun b => Finset.mem_filter.mpr ⟨((inLink l).mp d).2,
      .step (Finset.mem_filter.mp t).2 (Finset.mem_inter.mpr ⟨b,d⟩) l⟩⟩
  have one {y} (t : Net s (B ∩ internal s S) x y) : y ∈ component s S x A := by
    induction t with
    | self => exact compHas m
    | step _ b l ih =>
      obtain ⟨g,d⟩ := Finset.mem_inter.mp b
      exact (r ih d l).2 ((r ih d l).1.mpr g)
  have two {y} (t : Net s (A ∩ internal s S) x y) : Net s (B ∩ internal s S) x y := by
    induction t with
    | self => exact .self
    | step _ b l ih =>
      obtain ⟨g,d⟩ := Finset.mem_inter.mp b
      exact .step ih (Finset.mem_inter.mpr ⟨(r (one ih) d l).1.mp g,d⟩) l
  exact Finset.Subset.antisymm (fun _ k => one (Finset.mem_filter.mp k).2)
    (fun _ k => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp k).1,two (Finset.mem_filter.mp k).2⟩)

theorem compLocal (m : x ∈ S) :
    component s S x A = T ↔ component s S x (A ∩ incident s T) = T :=
  ⟨fun a => compEq m a (by simp),fun a => compEq m a (by simp)⟩

def connect (s : Rotor) (x y : Cell) (A : Patch) := bit (Net s A x y)

theorem connectMono (s : Rotor) (x y : Cell) : Monotone (connect s x y) :=
  fun _ _ a => bitLe (liftNet a)

theorem avAvoid (hp : p ∈ Icc (0:ℝ) 1) (h : incident s S ⊆ E) (m : x ∈ S)
    (sub : T ⊆ S) (u : Cell) :
    av p E (fun A => bit (component s S x A = T) * connect s u y (A \ incident s T)) ≤
    av p E (fun A => bit (component s S x A = T)) * av p E (connect s u y) := by
  have a := (nearGrow sub).trans h
  let G := fun A => bit (component s S x A = T)
  let F := connect s u y
  have r (A : Patch) : G A = G (A ∩ incident s T) := congrArg bit (propext (compLocal m))
  have l : av p (incident s T) G = av p E G :=
    (avProject p a G).symm.trans (avEq p fun A _ => (r A).symm)
  calc
    _ = av p E (fun A => F (A \ incident s T) * G (A ∩ incident s T)) :=
      avEq p fun A _ => (mul_comm (G A) _).trans (congrArg (_ * ·) (r A))
    _ = _ := avIndep p a F G
    _ ≤ _ := by
      rw [l,mul_comm]
      exact mul_le_mul_of_nonneg_left (avMono hp fun _ _ =>
        connectMono s u y Finset.sdiff_subset) (avPos hp fun _ => (bitRange _).1)

def gateways (s : Rotor) (S T : Patch) (c : Cell) : Prop :=
  ∃ u ∈ T, ∃ w ∉ S, link s c u w

def otherBank (s : Rotor) (S : Patch) (c : Cell) := if lo s c ∈ S then hi s c else lo s c

theorem farEnd (m : u ∈ S) (n : w ∉ S) (l : link s c u w) : otherBank s S c = w := by
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [otherBank, *]

theorem countDoors (m : x ∈ S) (s : Rotor) (A : Patch) :
    outlets s S x (A ∩ internal s S) =
    ∑ c ∈ incident s S, bit (gateways s S (component s S x A) c) := by
  refine Finset.sum_congr rfl fun c _ => congrArg bit (propext ?_)
  constructor
  · rintro ⟨u,b,w,n,l,g⟩
    exact ⟨u,Finset.mem_filter.mpr ⟨netStays m g,g⟩,w,n,l⟩
  · rintro ⟨u,b,w,n,l⟩
    exact ⟨u,(Finset.mem_filter.mp b).1,w,n,l,(Finset.mem_filter.mp b).2⟩

end
end TurmiteLean.Redraw.Probability.Bias
