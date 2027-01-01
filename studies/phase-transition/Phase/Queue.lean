import Bias.Subcritical
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}


/-- A finite window for counting all vertices reached from a set of seeds. -/
def reached (s : Rotor) (U Q A : Patch) := U.filter fun y => ∃ x ∈ Q, Net s A x y

/-- Charge even closed outgoing bonds, provided they belong to the ambient graph. -/
def doors (s : Rotor) (E S T : Patch) := E.filter fun c => gateways s S T c

def pending (s : Rotor) (E S T Q : Patch) :=
  Q ∪ (doors s E S T).image (otherBank s S)

theorem doorsSub : doors s E S T ⊆ E ∩ incident s T := by
  intro c h
  obtain ⟨a,u,b,w,_,l⟩ := Finset.mem_filter.mp h
  exact Finset.mem_inter.mpr ⟨a,(nearLink l).mpr (.inl b)⟩

theorem fuel (h : x ∉ Q) (s : Rotor) (E S T : Patch) :
    (E \ incident s T).card + (pending s E S T Q).card < E.card + (insert x Q).card := by
  have b := Finset.card_le_card (doorsSub (E:=E) (S:=S) (s:=s) (T:=T))
  have g := Finset.card_union_le Q ((doors s E S T).image (otherBank s S))
  have d := Finset.card_image_le (f:=otherBank s S) (s:=doors s E S T)
  have j := Finset.card_sdiff_add_card_inter E (incident s T)
  rw [Finset.card_insert_of_notMem h]
  unfold pending
  omega

theorem explore (m : x ∈ S) (a : A ⊆ E) (d : component s S x A = T) (U Q : Patch) :
    reached s U (insert x Q) A ⊆ T ∪ reached s U (pending s E S T Q) (A \ incident s T) := by
  subst T
  intro y hy
  obtain ⟨i,v,b,j⟩ := Finset.mem_filter.mp hy
  by_cases l : y ∈ component s S x A
  · exact Finset.mem_union_left _ l
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨i,?_⟩)
  by_cases g : ∃ z ∈ component s S x A, Net s A z y
  · obtain ⟨z,h,o⟩ := g
    obtain ⟨c,b,u,f,w,i,r,k⟩ := lastOutside o h l
    obtain ⟨e,t⟩ := Finset.mem_filter.mp f
    have n : w ∉ S := fun wS => i (Finset.mem_filter.mpr ⟨wS,
      .step t (Finset.mem_inter.mpr ⟨b,(inLink r).mpr ⟨e,wS⟩⟩) r⟩)
    exact ⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c,
      Finset.mem_filter.mpr ⟨a b,u,f,w,n,r⟩,farEnd e n r⟩),k⟩
  have h : v ∈ Q := (Finset.mem_insert.mp b).resolve_left fun eq =>
    g ⟨v,eq.symm ▸ compHas m,j⟩
  refine ⟨v,Finset.mem_union_left _ h,?_⟩
  have aux {z : Cell} (t : Net s A v z) (o : Net s A z y) :
      Net s (A \ incident s (component s S x A)) v z := by
    induction t with
    | self => exact .self
    | @step u w c t i e ih =>
      have k := appendNet (Net.step .self i e) o
      refine .step (ih k) (Finset.mem_sdiff.mpr ⟨i,?_⟩) e
      exact fun b => ((nearLink e).mp b).elim (fun d => g ⟨u,d,k⟩) (fun d => g ⟨w,d,o⟩)
  exact aux j .self

theorem factor (m : x ∈ S) (p : ℝ) (F : Patch → ℝ) (s : Rotor) (T E : Patch) :
    av p E (fun A => Bias.bit (component s S x A = T) * F (A \ incident s T)) =
    av p E (fun A => Bias.bit (component s S x A = T)) * av p (E \ incident s T) F := by
  let G := fun A => Bias.bit (component s S x A = T)
  have e (A : Patch) : G A = G (A ∩ incident s T) := congrArg Bias.bit (propext (compLocal m))
  have g : av p E G = av p (E ∩ incident s T) G := by
    rw [← avProject p Finset.inter_subset_left]
    exact avEq p fun A a => by rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr a,e A]
  have h : av p E (fun A => F (A \ (E ∩ incident s T))) = av p (E \ incident s T) F := by
    rw [← avProject p Finset.sdiff_subset]
    exact avEq p fun A a => congrArg F (by ext b; simp; grind)
  calc
    _ = av p E (fun A => F (A \ (E ∩ incident s T)) * G (A ∩ (E ∩ incident s T))) := by
      apply avEq
      intro A a
      rw [← Finset.inter_assoc,Finset.inter_eq_left.mpr a,← e A,mul_comm]
      rw [show A \ (E ∩ incident s T) = A \ incident s T by ext b; simp; grind]
    _ = _ := by rw [avIndep p Finset.inter_subset_left,h,← g,mul_comm]

end
end TurmiteLean.Redraw.Probability.Phase
