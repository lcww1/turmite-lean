import Bias.Memory
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

theorem byMasks {P : Tiles → Prop} (h : ∀ f, P f →
    ∃ d : Mask, f ∈ fits d ∧ ∀ g ∈ fits d, P g) : MeasurableSet {f | P f} := by
  let I := {d : Mask | ∀ g ∈ fits d, P g}
  have eq : {f | P f} = ⋃ d : I, fits d.val := by
    ext f
    constructor
    · intro p
      obtain ⟨d,u,t⟩ := h f p
      exact mem_iUnion.mpr ⟨⟨d,t⟩,u⟩
    · intro p
      obtain ⟨d,u⟩ := mem_iUnion.mp p
      exact d.property f u
  rw [eq]
  exact MeasurableSet.iUnion fun d => mfit _

theorem joinedM (s : Rotor) (a b : Cell) : MeasurableSet {g : Tiles | Joined s g a b} := by
  apply byMasks
  intro g h
  induction h with
  | here => exact ⟨∅,by simp [fits],fun _ _ => .here⟩
  | @step u w c _ z l ih =>
    obtain ⟨d,t,p⟩ := ih
    refine ⟨insert (c,s) d,?_,?_⟩
    · intro a e
      rcases Finset.mem_insert.mp e with rfl|e
      · exact z
      · exact t _ e
    intro r m
    exact .step (p r (fun _ e => m _ (Finset.mem_insert_of_mem e)))
      (m _ (Finset.mem_insert_self _ _)) l

theorem spanEq {n} (p : Ended f n) : spanOf f = n := by
  have h : ∃ m, Ended f m := ⟨_,p⟩
  have t := h.choose_spec
  rw [spanOf,dite_eq_left h]
  rcases lt_trichotomy h.choose n with a|a|a
  · exact (not_lt_of_ge (p.top _ a) t.stop).elim
  · exact a
  · exact (not_lt_of_ge (t.top _ a) p.stop).elim

theorem sameArc {n} (p : Ended f n) (s : Rotor) :
    ∃ d : Mask, f ∈ fits d ∧ ∀ g ∈ fits d, Ended g n ∧ arcCorners s g = arcCorners s f := by
  let d := (Finset.range n).image fun j => ((path f j).1,f (path f j).1)
  refine ⟨d,?_,?_⟩
  · intro a t
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp t
    rfl
  intro g u
  have eq := track (r:=f) (s:=g) (j:=n) (fun j l => u _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr l)))
  have t : Ended g n := by
    constructor
    · intro j l
      unfold path;rw [eq j l.le];exact p.top _ l
    · unfold path;rw [eq n le_rfl];exact p.stop
  refine ⟨t,?_⟩
  rw [arcCorners,arcCorners,spanEq p,spanEq t]
  exact Finset.image_congr fun j l => congrArg (Percolation.corner s) (eq j (Nat.le_of_lt_succ (Finset.mem_range.mp l)))

theorem arcM (s : Rotor) : Measurable (arcCorners s) := by
  let P (g : Tiles) := ∃ n, Ended g n
  have p : MeasurableSet {g | P g} := by
    apply byMasks
    rintro g ⟨n,h⟩
    obtain ⟨d,m,t⟩ := sameArc h s
    exact ⟨d,m,fun f e => ⟨n,(t f e).1⟩⟩
  apply measurable_to_countable'
  intro A
  have q : MeasurableSet {g | P g ∧ arcCorners s g = A} := by
    apply byMasks
    rintro g ⟨⟨n,h⟩,rfl⟩
    obtain ⟨d,m,t⟩ := sameArc h s
    exact ⟨d,m,fun f e => ⟨⟨n,(t f e).1⟩,(t f e).2⟩⟩
  have eq : arcCorners s ⁻¹' {A} = {g | P g ∧ arcCorners s g = A} ∪
      (if {Percolation.corner s home} = A then {g | P g}ᶜ else ∅) := by
    ext g
    by_cases a : P g
    · split <;> simp [a]
    have y : arcCorners s g = {Percolation.corner s home} := by
      rw [arcCorners,spanOf,dite_eq_right a];simp [path,follow]
    split <;> simp_all
  rw [eq]; apply q.union
  split
  · exact p.compl
  · exact MeasurableSet.empty

end
end TurmiteLean.Redraw.Probability.Bias
