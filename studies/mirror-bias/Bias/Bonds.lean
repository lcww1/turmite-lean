import Bias.Coins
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

inductive Net (s : Rotor) (A : Patch) (x : Cell) : Cell → Prop where
  | self : Net s A x x
  | step {u w c : Cell} : Net s A x u → c ∈ A → link s c u w → Net s A x w

theorem revBond (h : link s c u w) : link s c w u := h.symm

theorem appendNet (h : Net s A x y) (k : Net s A y z) : Net s A x z := by
  induction k with
  | self => exact h
  | step _ a l ih => exact .step ih a l

theorem reverseNet (h : Net s A x y) : Net s A y x := by
  induction h with
  | self => exact .self
  | step _ a l ih => exact appendNet (.step .self a (revBond l)) ih

theorem liftNet (a : A ⊆ B) (h : Net s A x y) : Net s B x y := by
  induction h with
  | self => exact .self
  | step _ m l ih => exact .step ih (a m) l

def incident (s : Rotor) (S : Patch) :=
  (S.biUnion fun x => ({x,(x.1-1,x.2),(x.1,x.2-1),(x.1-1,x.2-1)} : Patch)).filter
    fun c => lo s c ∈ S ∨ hi s c ∈ S

def internal (s : Rotor) (S : Patch) :=
  (incident s S).filter fun c => lo s c ∈ S ∧ hi s c ∈ S

theorem nearEnd : c ∈ incident s S ↔ lo s c ∈ S ∨ hi s c ∈ S := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨i,j⟩ := c
  rcases h with h|h
  · refine Finset.mem_biUnion.mpr ⟨_,h,?_⟩
    unfold lo;split <;> simp
  · refine Finset.mem_biUnion.mpr ⟨_,h,?_⟩
    unfold hi;split <;> simp

theorem bothEnds : c ∈ internal s S ↔ lo s c ∈ S ∧ hi s c ∈ S := by
  rw [internal,Finset.mem_filter,nearEnd];tauto

theorem nearLink (l : link s c u w) : c ∈ incident s S ↔ u ∈ S ∨ w ∈ S := by
  rw [nearEnd];rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto

theorem inLink (l : link s c u w) : c ∈ internal s S ↔ u ∈ S ∧ w ∈ S := by
  rw [bothEnds];rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto

theorem nearGrow (a : S ⊆ U) : incident s S ⊆ incident s U :=
  fun _ m => nearEnd.mpr ((nearEnd.mp m).imp (@a _) (@a _))

theorem nearOfIn : internal s S ⊆ incident s S :=
  fun _ m => nearEnd.mpr (.inl (bothEnds.mp m).1)

theorem netStays (m : x ∈ S) (h : Net s (A ∩ internal s S) x y) : y ∈ S := by
  cases h with
  | self => exact m
  | step _ a l => exact ((inLink l).mp (Finset.mem_inter.mp a).2).2

def farNet (s : Rotor) (U : Patch) (x : Cell) (A : Patch) : Prop :=
  ∃ y ∉ U, Net s A x y

theorem farGrow (a : A ⊆ B) (h : farNet s U x A) : farNet s U x B :=
  h.imp fun _ v => ⟨v.1,liftNet a v.2⟩

theorem farAlong (h : Net s A x y) (f : farNet s U y A) : farNet s U x A :=
  f.imp fun _ v => ⟨v.1,appendNet h v.2⟩

def shelter (s : Rotor) (U A : Patch) := U.filter fun x => ¬ farNet s U x A

theorem safeIff : x ∈ shelter s U A ↔ ¬ farNet s U x A := by
  rw [shelter,Finset.mem_filter]
  exact ⟨And.right,fun a => ⟨by by_contra n;exact a ⟨_,n,.self⟩,a⟩⟩

theorem lastOutside (h : Net s A x y) (a : x ∈ S) (b : y ∉ S) :
    ∃ c ∈ A, ∃ u ∈ S, ∃ w ∉ S, link s c u w ∧ Net s (A \ incident s S) w y := by
  induction h with
  | self => contradiction
  | @step u y c t m l ih =>
    by_cases k : u ∈ S
    · exact ⟨_,m,_,k,_,b,l,.self⟩
    obtain ⟨d,j,z,r,v,n,g,q⟩ := ih k
    exact ⟨d,j,z,r,v,n,g,.step q (Finset.mem_sdiff.mpr ⟨m,by rw [nearLink l];tauto⟩) l⟩

end
end TurmiteLean.Redraw.Probability.Bias
