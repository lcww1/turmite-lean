import Verify

namespace TurmiteLean.Highways.Islands.Edge.Lap
open Memory
variable {f : Lap} (e : f.Evidence)

theorem tick (g : Lap) (n : Nat) :
    g.clock (n+1)=g.clock n+(g.outwardTime n n + g.homeTime n n) := by
  unfold clock outwardTime homeTime
  grind

theorem later (g : Lap) (n : Nat) : g.clock n < g.clock (n+1) := by
  rw [tick];unfold outwardTime homeTime;omega

theorem find_lap (g : Lap) {N t : Nat} (lo : g.clock N ≤ t) :
    ∃ j, N≤j ∧ g.clock j≤t ∧ t<g.clock (j+1) := by
  have big (i : Nat) : i ≤ g.clock i := by
    induction i with
    | zero => omega
    | succ i ih => have := g.later i;omega
  obtain ⟨k,⟨nk,hi⟩,first⟩ := exists_least_nat (fun k => N≤k ∧ t<g.clock k)
    ⟨N+t+1,by omega,by have := big (N+t+1);omega⟩
  have gt : N<k := by
    apply Nat.lt_of_le_of_ne nk
    intro eq;rw [←eq] at hi;omega
  cases k with
  | zero => omega
  | succ j =>
    have := first j (by omega)
    exact ⟨j,by omega,by omega,hi⟩

include e

/-- Every departure in lap j is in the original band expanded by j.
This confines the complete intervening trajectories, not only samples. -/
theorem moving_band {j t : Nat} (lo : f.clock j≤t) (hi : t<f.clock (j+1)) :
    f.p.Exterior (j:Int) (Z t) ∧ ¬ f.p.Exterior ((f.m:Int)+j) (Z t) := by
  have within := ((cert e).block j j _ (stage e j)).2
  have lt : t-f.clock j < (cert e).duration j j := by
    change _ < f.outwardTime j j+f.homeTime j j
    rw [tick] at hi;omega
  have got := within _ lt
  rw [←time_add,Nat.add_sub_of_le lo] at got
  change StripMotion.Image f.p j j f.Need (Z t) at got
  obtain ⟨z,hz,toZ⟩ := got
  have out := outside e z hz
  have ex : f.p.Expand j z (Z t) := toZ
  have a := (f.p.outward (m:=0) (by omega) out ex).mp out
  have b := mt (f.p.outward (m:=f.m) (by omega) out ex).mpr hz.1
  simp only [StripGeometry.span,f.unit,Int.mul_one,Int.zero_add] at a b
  exact ⟨a,b⟩

theorem retired (n : Nat) {t : Nat} (lo : f.clock n≤t) : f.p.Exterior (n:Int) (Z t) := by
  obtain ⟨j,hn,l,r⟩ := f.find_lap lo
  have far := (moving_band e l r).1
  unfold StripGeometry.Plan.Exterior at far ⊢
  omega

theorem abandons (z : Cell) : ∃ N, ∀ t, N≤t → Z t ≠ z := by
  let n := max (max (f.p.left-z.1) (z.1-f.p.right)) (max (f.p.low-z.2) (z.2-f.p.high))
  refine ⟨f.clock n.toNat,?_⟩
  intro t late same
  have := retired e n.toNat late
  rw [same] at this
  unfold StripGeometry.Plan.Exterior at this
  unfold n at this
  omega

theorem finite_abandoned (xs : List Cell) : ∃ N, ∀ t, N≤t → Z t ∉ xs := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons z zs ih =>
    obtain ⟨n,h⟩ := abandons e z
    obtain ⟨m,k⟩ := ih
    exact ⟨max n m,fun t l => fun a => (List.mem_cons.mp a).elim
      (h t (by omega)) (k t (by omega))⟩

end TurmiteLean.Highways.Islands.Edge.Lap
