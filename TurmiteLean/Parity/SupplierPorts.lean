import TurmiteLean.Parity.RingTrips

/-! Two reads in a lap use all four neighbours. Each side can be
charged separately, with at most one missing clock at an interval end. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread

open Excursion

variable {σ : SymbolField} {hb : BlockAligned σ} {a n i t u : Nat} {x z : Cell}

def OnLap (σ : SymbolField) (hb : BlockAligned σ) (i t : Nat) :=
  returnTime σ hb.finiteRotorSupport i ≤ t ∧ t < returnTime σ hb.finiteRotorSupport (i+1)

/-- On one lap every incoming port and every outgoing port occurs
at most once. The two reads need not be consecutive clocks. -/
theorem ports (p : OnLap σ hb i t) (q : OnLap σ hb i u)
    (ne : t ≠ u) (xt : (W σ t).cell = x) (xu : (W σ u).cell = x) (d : Side) :
    ∃ v, (v = t ∨ v = u) ∧
      (if entryB (oddColour x) d then (W σ v).heading.opposite = d
       else exitSide (W σ v) = d) := by
  let T := returnTime σ hb.finiteRotorSupport i
  let lap := stageLap σ hb.finiteRotorSupport i
  unfold OnLap at p q
  rw [returnTime_succ] at p q
  change T ≤ t ∧ t < T+lap.length at p
  change T ≤ u ∧ u < T+lap.length at q
  have ht : T+(t-T) = t := by omega
  have hu : T+(u-T) = u := by omega
  have st : t-T < lap.length := by omega
  have su : u-T < lap.length := by omega
  have out := VisitOrder.opposite_exits_in_lap σ hb i (t-T) (u-T) st su (by omega)
  dsimp only at out
  unfold T at ht hu
  rw [ht,hu] at out
  have opposite := out (xt.trans xu.symm)
  have different : (W σ t).heading.opposite ≠ (W σ u).heading.opposite := by
    intro same
    have head (v : Nat) (hv : v < lap.length) :
        incoming (W σ (T+v)) = itinerary (lapIter i σ) v := by
      unfold T
      rw [W_returnTime_add σ hb]
      exact (prefix_invariant _ _ _ lap (stageH1 σ hb i) v (Nat.le_of_lt hv)).head
    apply ne
    have h := lap.injective _ _ st su (by
      rw [← head _ st,← head _ su]
      unfold T
      rw [ht,hu]
      simp only [incoming,xt,xu,same])
    unfold T at h
    omega
  have b : entryB (oddColour x) (W σ t).heading.opposite = true := by
    rw [← xt]; exact arrival_W σ t
  have c : entryB (oddColour x) (W σ u).heading.opposite = true := by
    rw [← xu]; exact arrival_W σ u
  have e : entryB (oddColour x) (exitSide (W σ t)) = false := by
    have val (a : Bool) (s : Side) (r : Rotor) :
        entryB a s.opposite = true → entryB a (turn r s) = false := by
      cases a <;> cases s <;> cases r <;> decide
    exact val _ _ _ b
  by_cases test : entryB (oddColour x) d = true
  · have axes (a : Bool) (s j k : Side) :
        entryB a s = true → entryB a j = true → entryB a k = true → j ≠ k → j = s ∨ k = s := by
      cases a <;> cases s <;> cases j <;> cases k <;> decide
    rcases axes _ _ _ _ test b c different with h|h
    · exact ⟨t,.inl rfl,by simpa [test]⟩
    · exact ⟨u,.inr rfl,by simpa [test]⟩
  · have axes (a : Bool) (s j : Side) :
        entryB a s ≠ true → entryB a j = false → j = s ∨ j.opposite = s := by
      cases a <;> cases s <;> cases j <;> decide
    rcases axes _ _ _ test e with h|h
    · exact ⟨t,.inl rfl,by simpa [test]⟩
    · exact ⟨u,.inr rfl,by simp [test,opposite,h]⟩

/-- The two departure clocks are strictly internal to the gap. -/
structure Twice (σ : SymbolField) (hb : BlockAligned σ) (a n i : Nat)
    (x : Cell) (t u : Nat) : Prop where
  first : OnLap σ hb i t
  second : OnLap σ hb i u
  before : t < u
  start : a < t
  stop : u+1 < a+n
  left : (W σ t).cell = x
  right : (W σ u).cell = x

theorem Twice.neighbour_visit (h : Twice σ hb a n i x t u) (adj : Adjacent x z) :
    ∃ v, a ≤ v ∧ v < a+n ∧ (W σ v).cell = z ∧
      (v+1=t ∨ v+1=u ∨ v=t+1 ∨ v=u+1) := by
  obtain ⟨d,rfl⟩ := adj
  obtain ⟨v,hit,side⟩ := ports h.first h.second (Nat.ne_of_lt h.before) h.left h.right d
  have atV : (W σ v).cell = x := by rcases hit with rfl|rfl; exact h.left; exact h.right
  have := h.start
  have := h.before
  have := h.stop
  split at side
  · refine ⟨v-1,by omega,by omega,?_,by omega⟩
    rw [W_pred_cell,show v-1+1=v by omega,atV,side]
  · exact ⟨v+1,by omega,by omega,by rw [W_succ_cell,atV,side],by omega⟩

theorem Twice.positive (h : Twice σ hb a n i x t u) (adj : Adjacent x z) :
    0 < departureCount σ a n z := by
  obtain ⟨v,lo,hi,here,_⟩ := h.neighbour_visit adj
  exact departureCount_pos σ a n _ (v-a) (by omega) (by rw [show a+(v-a)=v by omega,here])

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread
