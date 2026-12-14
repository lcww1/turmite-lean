import TurmiteLean.Parity.HeavyNeighbours

/-! Follow the larger count in an adjacent pair of directions.
The route uses the gap's footprint. Its edges need not have been
traversed by the ant in this order. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access

open Excursion

def along (c : Cell) : Side → Int
  | .north => c.2
  | .east => c.1
  | .south => -c.2
  | .west => -c.1

def rank (s t : Side) (c : Cell) := along c s + along c t

private theorem progress (s t : Side) (ne : s ≠ t) (adj : s ≠ t.opposite) (c : Cell) :
    rank s t (neighbour c s) = rank s t c + 1 ∧
    rank s t (neighbour c t) = rank s t c + 1 := by
  cases s <;> cases t <;> simp_all [rank,along,neighbour,Side.opposite] <;> omega

def advance (N : Cell → Nat) (s t : Side) (c : Cell) :=
  if N (neighbour c t) ≤ N (neighbour c s) then neighbour c s else neighbour c t

/-- The first site at or below the cutoff. The intermediate vertices
are heavy and the length counts grid edges. -/
inductive Route (N : Cell → Nat) (s t : Side) : Cell → Cell → Nat → Prop
  | stop (c : Cell) (done : N c ≤ 32) : Route N s t c c 0
  | step {c z : Cell} {j : Nat} (heavy : 32 < N c)
      (tail : Route N s t (advance N s t c) z j) : Route N s t c z (j+1)

private theorem upper (f : Cell → Int) (cs : List Cell) : ∃ b, ∀ c ∈ cs, f c ≤ b := by
  induction cs with
  | nil => exact ⟨0,by simp⟩
  | cons c cs ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max (f c) b,?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl|m
    · omega
    · have := h d m
      omega

/-- Every heavy cell has a route in each quadrant ending at a site
with seven to 32 departures. The last inequality also gives a lower
bound on the length when the starting count is large. -/
theorem escape (σ : SymbolField) (a n : Nat) (s t : Side)
    (ne : s ≠ t) (adj : s ≠ t.opposite) (c : Cell)
    (heavy : 32 < departureCount σ a n c) :
    ∃ z j, Route (departureCount σ a n) s t c z j ∧
      z ∈ pool 32 (trace σ a n) ∧ 7 ≤ departureCount σ a n z ∧
      0 < j ∧ rank s t z = rank s t c + j ∧
      departureCount σ a n c + 2 ≤ 4^j * (departureCount σ a n z + 2) := by
  let N := departureCount σ a n
  obtain ⟨b,lim⟩ := upper (rank s t) (touched (trace σ a n))
  suffices ∀ fuel : Nat, ∀ x : Cell, 32 < N x → b < rank s t x + fuel →
      ∃ z j, Route N s t x z j ∧ z ∈ pool 32 (trace σ a n) ∧ 7 ≤ N z ∧
        0 < j ∧ rank s t z = rank s t x + j ∧ N x + 2 ≤ 4^j * (N z + 2) by
    exact this (b-rank s t c+1).toNat c heavy (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro x h bd
    have := lim x (positive_touched σ a n x (Nat.lt_trans (by decide : 0 < 32) h))
    omega
  | succ k ih =>
    intro x h bd
    let y := advance N s t x
    have move : rank s t y = rank s t x + 1 := by
      obtain ⟨l,r⟩ := progress s t ne adj x
      unfold y advance
      split <;> assumption
    have grow : N x + 2 ≤ 4 * (N y + 2) := by
      have p : N x ≤ 2 * (N (neighbour x s) + N (neighbour x t)) + 6 :=
        traffic σ a n x s t ne adj
      unfold y advance
      split <;> omega
    have base : 7 ≤ N y := by omega
    rcases Nat.lt_or_ge 32 (N y) with far|done
    · obtain ⟨z,j,path,mem,low,_,eq,le⟩ := ih y far (by omega)
      refine ⟨z,j+1,.step h path,mem,low,by omega,by omega,?_⟩
      rw [Nat.pow_succ,Nat.mul_comm (4^j),Nat.mul_assoc]
      exact Nat.le_trans grow (Nat.mul_le_mul_left _ le)
    · exact ⟨y,1,.step h (.stop _ done),light σ a n y (by change 0 < N y; omega) done,
        base,by decide,by omega,grow⟩

/-- The connected component of the origin in the grid induced by
sites with more than 32 departures. Empty if the origin is light. -/
inductive Core (N : Cell → Nat) : Cell → Prop
  | root (h : 32 < N (0,0)) : Core N (0,0)
  | step {x y : Cell} (p : Core N x) (edge : Adjacent x y) (h : 32 < N y) : Core N y

def Rim (N : Cell → Nat) (z : Cell) :=
  7 ≤ N z ∧ N z ≤ 32 ∧ ∃ x, Core N x ∧ Adjacent x z

theorem route_rim (N : Cell → Nat) (s t : Side) (c z : Cell) (j : Nat)
    (path : Route N s t c z j) (low : 7 ≤ N z) (core : Core N c) : Rim N z := by
  induction path with
  | stop x done => cases core <;> omega
  | @step x z j h path ih =>
    have edge : Adjacent x (advance N s t x) := by
      unfold advance
      split
      · exact ⟨s,rfl⟩
      · exact ⟨t,rfl⟩
    rcases Nat.lt_or_ge 32 (N (advance N s t x)) with heavy|small
    · exact ih low (.step core edge heavy)
    · cases path with
      | stop => exact ⟨low,small,x,core,edge⟩
      | step => omega

/-- Two distinct light endpoints, on opposite sides of the diagonal
through the given site. Endpoints for different starts may coincide. -/
theorem two_on_rim (σ : SymbolField) (a n : Nat) (c : Cell)
    (core : Core (departureCount σ a n) c) :
    ∃ u v, u ≠ v ∧ Rim (departureCount σ a n) u ∧ Rim (departureCount σ a n) v ∧
      u ∈ pool 32 (trace σ a n) ∧ v ∈ pool 32 (trace σ a n) ∧
      v.1 + v.2 < c.1 + c.2 ∧ c.1 + c.2 < u.1 + u.2 := by
  have heavy : 32 < departureCount σ a n c := by cases core <;> assumption
  obtain ⟨u,i,p,um,ul,ip,up,_⟩ := escape σ a n .north .east (by decide) (by decide) c heavy
  obtain ⟨v,j,q,vm,vl,jp,vp,_⟩ := escape σ a n .south .west (by decide) (by decide) c heavy
  simp only [rank,along] at up vp
  exact ⟨u,v,by intro e; subst v; omega,route_rim _ _ _ _ _ _ p ul core,
    route_rim _ _ _ _ _ _ q vl core,um,vm,by omega,by omega⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access
