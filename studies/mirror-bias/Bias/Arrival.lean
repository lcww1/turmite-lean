import Home.Arc
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
variable {v : Word}
open scoped symmDiff


/-- An upper-arc hit. The last pose is a read, not the mirror crossing. -/
def Hit (r : Tiles) (c : Cell) := ∃ j : ℕ, (follow r home j).1 = c ∧
    ∀ i ≤ j, 0 ≤ (follow r home i).1.2

theorem track {r s : Tiles} {j : ℕ}
    (eq : ∀ i < j, s (follow r home i).1 = r (follow r home i).1) :
    ∀ i ≤ j, follow s home i = follow r home i := by
  intro i h
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [follow,follow,ih (by omega)]
    simp only [next,eq i h]

theorem hitLocal {r : Tiles} {c : Cell} (h : Hit r c) :
    ∃ d : Mask, (∀ i ∈ d, 0 ≤ i.1.2) ∧ r ∈ fits d ∧ ∀ s ∈ fits d, Hit s c := by
  obtain ⟨j,e,u⟩ := h
  let d := (Finset.range j).image fun i => ((follow r home i).1,r (follow r home i).1)
  refine ⟨d,?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,b,rfl⟩ := Finset.mem_image.mp ht
    exact u i (Finset.mem_range.mp b).le
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    rfl
  intro s hs
  have p := track (r:=r) (s:=s) (j:=j) (fun i hi =>
    hs _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))
  exact ⟨j,by rw [p _ le_rfl,e],fun i hi => by rw [p i hi];exact u i hi⟩

theorem hitMeas (c : Cell) : MeasurableSet {r | Hit r c} := by
  let I := {d : Mask | ∀ s ∈ fits d, Hit s c}
  have eq : {r | Hit r c} = ⋃ d : I, fits d.val := by
    ext r
    constructor
    · intro h
      obtain ⟨d,_,t,p⟩ := hitLocal (c:=c) (r:=r) h
      exact mem_iUnion.mpr ⟨⟨d,p⟩,t⟩
    · intro h
      obtain ⟨d,t⟩ := mem_iUnion.mp h
      exact d.property _ t
  rw [eq]
  exact MeasurableSet.iUnion fun d => mfit _

def Adj (c d : Cell) := 0 ≤ d.2 ∧
  (((c.1+c.2)%2 = 0 ∧ d.2 = c.2 ∧ (d.1=c.1+1 ∨ d.1=c.1-1)) ∨
   ((c.1+c.2)%2 = 1 ∧ d.1 = c.1 ∧ (d.2=c.2+1 ∨ d.2=c.2-1)))

theorem aim {p : Position} (t : Proper p) {d} (a : Adj p.1 d) :
    ∃ z : Rotor, neighbour p.1 (Parity.turn z p.2) = d := by
  obtain ⟨⟨x,y⟩,k⟩ := p
  obtain ⟨u,w⟩ := d
  have e : neighbour (x,y) (Parity.turn .left k) = (u,w) ∨
      neighbour (x,y) (Parity.turn .right k) = (u,w) := by
    cases k <;> simp [Proper,Adj,neighbour,Parity.turn,Parity.turnLeft,Parity.turnRight] at * <;> omega
  exact e.elim (fun h => ⟨.left,h⟩) (fun h => ⟨.right,h⟩)

/-- Which turn suffices is determined strictly before the first read. -/
theorem target {r : Tiles} {c d} (h : Hit r c) (a : Adj c d) :
    ∃ z, ∀ s : Tiles, (∀ b, b ≠ c → s b = r b) →
      Hit s c ∧ (s c = z → Hit s d) := by
  let P := fun j => (follow r home j).1 = c ∧ ∀ i ≤ j, 0 ≤ (follow r home i).1.2
  have e : ∃ j, P j := h
  let j := Nat.find e
  have m : P j := Nat.find_spec e
  obtain ⟨z,q⟩ := aim (proper_follow r j) (m.1.symm ▸ a : Adj (follow r home j).1 d)
  refine ⟨z,?_⟩
  intro s same
  have g := track (r:=r) (s:=s) (j:=j) (fun i hi => same _ (fun t =>
    Nat.find_min e hi ⟨t,fun k hk => m.2 k (by omega)⟩))
  have b : ∀ i ≤ j, 0 ≤ (follow s home i).1.2 :=
    fun i hi => by rw [g i hi];exact m.2 i hi
  refine ⟨⟨j,by rw [g j le_rfl,m.1],b⟩,fun t => ?_⟩
  have u : (follow s home (j+1)).1 = d := by
    rw [follow,g j le_rfl]
    simp only [next,show s (follow r home j).1 = z by rw [m.1,t],q]
  refine ⟨j+1,u,fun i hi => ?_⟩
  rcases eq_or_lt_of_le hi with eq|lt
  · rw [eq,u];exact a.1
  · exact b i (by omega)

theorem hitOfChange {r : Tiles} {p : Position} {z} (a : Walk r p z)
    {c : Cell} {b} (i : (c,b) ∈ z) :
    ∃ j, (follow r p j).1 = c ∧ ∀ k ≤ j, 0 ≤ (follow r p k).1.2 := by
  induction a with
  | stop => simp at i
  | @step p z t _ ih =>
    rcases Finset.mem_union.mp (Finset.symmDiff_subset_union i) with l|l
    · obtain ⟨j,e,f⟩ := ih l
      have w (u : ℕ) : follow r p (u+1) = follow r (next r p) u := by
        rw [Nat.add_comm,follow_add];rfl
      refine ⟨j+1,by rw [w,e],?_⟩
      rintro (_|k) hk
      · exact t
      · rw [w];exact f _ (by omega)
    · exact ⟨0,(Prod.mk.inj (Finset.mem_singleton.mp l)).1.symm,by simp [follow,t]⟩

end
end TurmiteLean.Redraw.Probability.Bias
