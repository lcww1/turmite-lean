import TurmiteLean.Parity.RadialHidden

/-! Every charged landing occurs twice with a visit to the gate in
between. The second arrival may be exactly the end of the interval. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial

structure Trip (σ : SymbolField) (a n : Nat) (e : Event) (u g v : Nat) : Prop where
  start : a ≤ u
  before : u ≤ g
  after : g ≤ v
  strict : u < v
  stop : v ≤ a+n
  first : (W σ u).cell = neighbour e.1 e.2
  back : (W σ g).cell = gate
  last : (W σ v).cell = neighbour e.1 e.2

private theorem unpack {e : Event} (start : SymbolField) (S : List Cell) (k : LineKey)
    (p t : List Event) (he : e ∈ marks start S k p t) :
    ∃ l r, t = l ++ e::r ∧ charged start S k (p++l) e = true := by
  induction t generalizing p with
  | nil => simp [marks] at he
  | cons x t ih =>
    rw [marks] at he
    have more (h : e ∈ marks start S k (p++[x]) t) :
        ∃ l r, x::t = l ++ e::r ∧ charged start S k (p++l) e = true := by
      obtain ⟨l,r,rfl,c⟩ := ih _ h
      exact ⟨x::l,r,rfl,by simpa using c⟩
    split at he
    · rcases List.mem_cons.mp he with rfl|tail
      · exact ⟨[],t,rfl,by simpa⟩
      · exact more tail
    · exact more he

/-- The clipped ledger event has two actual occurrences, irrespective
of whether its last excursion closes before the discovery. -/
theorem repeats {σ : SymbolField} {a n : Nat} {ks : List LineKey} {e : Event}
    (he : e ∈ chargedEvents (W σ a).symbols (touched (trace σ a n)) ks (trace σ a n)) :
    ∃ u v, a ≤ u ∧ u < v ∧ v < a+n ∧ atClock σ u = e ∧ atClock σ v = e := by
  obtain ⟨k,_,m⟩ := List.mem_flatMap.mp he
  obtain ⟨l,r,eq,hit⟩ := unpack _ _ _ _ _ m
  have len : n = l.length + (r.length+1) := by
    simpa [trace_length] using congrArg List.length eq
  have h : (trace σ a n)[l.length]? = some e := by simp [eq]
  have now : atClock σ (a+l.length) = e := VisitOrder.trace_at _ _ _ _ _ h
  have pre : trace σ a l.length = l := by
    have cut := congrArg (List.take l.length) eq
    rw [len,trace_append] at cut
    simpa [trace_length] using cut
  rw [List.nil_append,← pre,← now] at hit
  obtain ⟨_,_,j,_,lt,_,prior,_⟩ := charged_excursion σ a l.length _
    (distinct_keys _) k hit
  exact ⟨a+j,a+l.length,by omega,by omega,by omega,prior.trans now,now⟩

/-- Extension of gate separation from south exits to arbitrary directed
edges. A repeated north departure at the gate uses the second gate clock. -/
theorem via_gate (σ : SymbolField) (hb : BlockAligned σ) (u v : Nat) (lt : u < v)
    (same : atClock σ u = atClock σ v) :
    ∃ g, u < g ∧ g ≤ v ∧ (W σ g).cell = gate := by
  have pos : (W σ u).cell = (W σ v).cell := congrArg Prod.fst same
  have exit : exitSide (W σ u) = exitSide (W σ v) := congrArg Prod.snd same
  obtain ⟨i,lo,hi⟩ := clock_in_lap σ hb u
  let T := returnTime σ hb.finiteRotorSupport i
  let L := (stageLap σ hb.finiteRotorSupport i).length
  change T ≤ u at lo
  change u < T+L at hi
  have beyond : T+L ≤ v := by
    apply Nat.le_of_not_lt
    intro h
    have opp := VisitOrder.opposite_exits_in_lap σ hb i (u-T) (v-T)
      (show u-T < L by omega) (show v-T < L by omega) (by omega)
    dsimp only at opp
    simp only [T] at lo opp
    rw [Nat.add_sub_of_le lo,Nat.add_sub_of_le (by omega : returnTime σ hb.finiteRotorSupport i ≤ v),
      pos,exit] at opp
    exact Side.opposite_ne _ (opp rfl).symm
  have home := (gate_iff_return σ hb (T+L-1)).mpr
    ⟨i+1,by rw [returnTime_succ]; change T+L-1+1 = T+L; omega⟩
  by_cases eq : u = T+L-1
  · exact ⟨v,lt,Nat.le_refl _,pos.symm.trans (eq.symm ▸ home.1)⟩
  · exact ⟨T+L-1,by omega,by omega,home.1⟩

theorem round_trip {σ : SymbolField} (hb : BlockAligned σ) {a n : Nat}
    {ks : List LineKey} {e : Event}
    (he : e ∈ chargedEvents (W σ a).symbols (touched (trace σ a n)) ks (trace σ a n)) :
    ∃ u g v, Trip σ a n e u g v := by
  obtain ⟨u,v,start,lt,stop,p,q⟩ := repeats he
  obtain ⟨g,b,c,h⟩ := via_gate σ hb u v lt (p.trans q.symm)
  have lands (i : Nat) (hi : atClock σ i = e) :
      (W σ (i+1)).cell = neighbour e.1 e.2 := by rw [← hi]; rfl
  exact ⟨u+1,g,v+1,by omega,by omega,by omega,by omega,by omega,lands u p,h,lands v q⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial
