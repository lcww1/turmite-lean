import TurmiteLean.Parity.SyncEdge

/-! An edge sample may include interior crossings that cannot end
a trip. Keep those for the phase test. Reserve only the trip starts
on which the requested leg can actually occur. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync

abbrev Stamp := Nat × Nat × Nat × Point

def reserve (outward : Bool) (q : Stamp) : Bool :=
  let (s,v,t,_) := q
  decide (if outward then s = t ∧ t+3 < v else s < t ∧ t+3 = v)

def budget (outward : Bool) (qs : List Stamp) :=
  (qs.filter (reserve outward)).map Prod.fst

/-- s and v are successive core clocks. The middle step of this
four-clock interval is a directed crossing inside the first ring. -/
def Recorded (σ : SymbolField) (a n : Nat) (x : Cell) (d : Side) (q : Stamp) :=
  let (s,v,t,h) := q
  Trip σ a n s v ∧ s ≤ t ∧ t+3 ≤ v ∧ Edge σ a n x d t ∧ ranks σ a x d t = h

/-- Only an upper bound on visits at z is required. The productive
read establishes that z is actually visited. -/
structure Gate (N : Cell → Nat) (x : Cell) (d : Side) (outward : Bool)
    (r : Rotor) (z : Cell) : Prop where
  first : Boundary N x
  second : Boundary N (neighbour x d)
  small : N z ≤ 32
  outside : ¬ Boundary N z
  ports : if outward then Core N (source x d r) ∧ target x d (Tile.switchRotor r) = z
          else source x d r = z ∧ Core N (target x d (Tile.switchRotor r))

variable {σ : SymbolField} {a n : Nat} {x z : Cell} {d : Side} {r : Rotor} {outward : Bool}

private theorem low (N : Cell → Nat) (z : Cell) (small : N z ≤ 32) : ¬ Core N z := by
  intro h
  cases h <;> omega

/-- A successful word is necessarily at the correct end of its trip.
In particular, a K-to-K fold cannot consume a reservation. -/
theorem charge (gate : Gate (departureCount σ a n) x d outward r z) (q : Stamp)
    (rec : Recorded σ a n x d q)
    (word : turns (base σ a x d) q.2.2.2 = (r,Tile.switchRotor r)) :
    reserve outward q = true ∧ near σ a n q.1 z := by
  obtain ⟨s,v,t,h⟩ := q
  obtain ⟨p,l,u,e,rank⟩ := rec
  have code : pair σ t = (r,Tile.switchRotor r) := by rw [e.phase,rank]; exact word
  obtain ⟨before,after⟩ := e.ports
  rw [code] at before after
  have b : Boundary (departureCount σ a n) (W σ (t+1)).cell := by
    rw [e.atX]; exact gate.first
  have c : Boundary (departureCount σ a n) (W σ (t+2)).cell := by
    rw [e.atY]; exact gate.second
  have no := low _ _ gate.small
  have port := gate.ports
  cases outward with
  | true =>
    have core : Core (departureCount σ a n) (W σ t).cell := by rw [before]; exact port.1
    have eq := after.trans port.2
    have start : s = t := Nat.le_antisymm l (Nat.le_of_not_lt (fun lt => p.absent _ lt (by omega) core))
    have stop : t+3 < v := Nat.lt_of_le_of_ne u (by
      intro same; apply no; rw [← eq,same]; exact p.returns)
    have last : t+3 ≠ v-1 := by
      intro same
      apply gate.outside
      rw [← eq,same]
      exact p.ends.2
    refine ⟨by simp [reserve,start,stop],v,t+3,p,by omega,by omega,eq,
      gate.small,gate.outside,.inl ⟨by omega,?_⟩⟩
    intro j lo hi
    rcases (show j = t+1 ∨ j = t+2 by omega) with rfl|rfl <;> assumption
  | false =>
    have core : Core (departureCount σ a n) (W σ (t+3)).cell := by rw [after]; exact port.2
    have eq := before.trans port.1
    have stop : t+3 = v := Nat.le_antisymm u (Nat.le_of_not_lt (fun lt => p.absent _ (by omega) lt core))
    have start : s < t := Nat.lt_of_le_of_ne l (by
      intro same; apply no; rw [← eq,← same]; exact p.departs)
    have first : t ≠ s+1 := by
      intro same
      apply gate.outside
      rw [← eq,same]
      exact p.ends.1
    refine ⟨by simp [reserve,start,stop],v,t,p,by omega,by omega,eq,
      gate.small,gate.outside,.inr ⟨by omega,?_⟩⟩
    intro j lo hi
    rcases (show j = t+1 ∨ j = t+2 by omega) with rfl|rfl <;> assumption

/-- Covering schedules support a leg even when neither initial phase
is specified. Restricting the schedule to a sublist is permitted. -/
theorem covered (gate : Gate (departureCount σ a n) x d outward r z)
    (qs : List Stamp) (record : ∀ q ∈ qs, Recorded σ a n x d q)
    (full : Covers (qs.map fun q => q.2.2.2)) :
    ∃ s ∈ budget outward qs, near σ a n s z := by
  obtain ⟨v,mem,hit⟩ := (covers_iff _).mp full (base σ a x d) r (Tile.switchRotor r)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  obtain ⟨inside,nearby⟩ := charge gate q (record q hq) hit
  exact ⟨_,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,inside⟩,rfl⟩,nearby⟩

/-- A single strictly internal crossing and the two complementary
increments substitute for the full grid. Either target can use this
argument, with opposite choices of r. -/
theorem anchored (gate : Gate (departureCount σ a n) x d outward r z)
    (k : Rotor) (flat : CoreSide (departureCount σ a n) x d k)
    (q h j : Stamp) (rq : Recorded σ a n x d q)
    (rh : Recorded σ a n x d h) (rj : Recorded σ a n x d j)
    (lo : q.1 < q.2.2.1) (hi : q.2.2.1+3 < q.2.1)
    (step : splitRanks q.2.2.2 h.2.2.2 j.2.2.2) :
    ∃ s ∈ budget outward [h,j], near σ a n s z := by
  obtain ⟨s,v,t,pt⟩ := q
  obtain ⟨p,_,_,e,eq⟩ := rq
  have same := interior_equal flat e p lo hi
  rw [e.phase,eq] at same
  have hit : turns (base σ a x d) h.2.2.2 = (r,Tile.switchRotor r) ∨
      turns (base σ a x d) j.2.2.2 = (r,Tile.switchRotor r) := by
    rcases stagger _ _ _ _ step same with ⟨u,w⟩|⟨u,w⟩ <;>
      cases r <;> simp [u,w,Tile.switchRotor]
  rcases hit with u|w
  · obtain ⟨yes,leg⟩ := charge gate h rh u
    exact ⟨_,List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨by simp,yes⟩,rfl⟩,leg⟩
  · obtain ⟨yes,leg⟩ := charge gate j rj w
    exact ⟨_,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨by simp,yes⟩,rfl⟩,leg⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync
