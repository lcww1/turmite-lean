import TurmiteLean.Parity.SyncEdge

/-! Repeated south crossings of the reflection axis can never break
the equality of the two rotors. A complete rank schedule is therefore
impossible on these edges, at every scale. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync

private theorem head (σ : SymbolField) (hb : BlockAligned σ) (i j : Nat)
    (hj : j ≤ (stageLap σ hb.finiteRotorSupport i).length) :
    incoming (W σ (returnTime σ hb.finiteRotorSupport i+j)) = itinerary (lapIter i σ) j := by
  rw [W_returnTime_add σ hb]
  exact (prefix_invariant _ _ _ _ (stageH1 σ hb i) j hj).head

/-- The lower arrival is exactly halfway through a lap. The read
before the upper site mirrors the read after the lower site. -/
theorem middle (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n t : Nat) (k : Int) (e : Edge σ a n (k,0) .south t) :
    (W σ (t+3)).cell = reflectCell (W σ t).cell := by
  obtain ⟨i,lo,hi⟩ := clock_in_lap σ hb (t+2)
  rw [returnTime_succ] at hi
  let T := returnTime σ hb.finiteRotorSupport i
  let L := (stageLap σ hb.finiteRotorSupport i).length
  change T ≤ t+2 at lo
  change t+2 < T+L at hi
  have link : incoming (W σ (t+2)) = cross (axisHalfEdge k) := by
    change cross (⟨(W σ (t+1)).cell,exitSide (W σ (t+1))⟩ : LatticeHalfEdge) = _
    rw [e.atX,e.arrow]
    rfl
  have start : T ≤ t := by
    have origin : (W σ T).cell = (0,0) := (atOrigin_W_returnTime σ hb i).1
    have north : (W σ T).heading = .north := (atOrigin_W_returnTime σ hb i).2
    by_cases l : T = t+2
    · rw [l,e.atY] at origin
      simp [neighbour] at origin
    by_cases r : T = t+1
    · have arrow := e.arrow
      rw [← r] at arrow
      unfold exitSide at arrow
      rw [north] at arrow
      generalize rotorOf ((W σ T).symbols (W σ T).cell) = b at arrow
      cases b <;> simp [turn,turnLeft,turnRight] at arrow
    omega
  let j := t+2-T
  have hj : j < L := by unfold j; omega
  have onLine : OnMirrorLine (itinerary (lapIter i σ) j) := by
    rw [← head σ hb i j (Nat.le_of_lt hj)]
    change OnMirrorLine (incoming (W σ (T+j)))
    rw [show T+j = t+2 by unfold j; omega,link]
    exact onMirrorLine_cross_axisHalfEdge k
  have half := (itinerary_onMirrorLine_iff (stage_reflect σ hr i)
    (stageLap σ hb.finiteRotorSupport i) j hj).mp onLine
  change j = 0 ∨ 2*j = L at half
  unfold j at half
  have mir := (mirror_clock σ hb hr i (t-T) (show t-T < L by omega)).1
  change (W σ (T+(L-(t-T+1)))).cell = reflectCell (W σ (T+(t-T))).cell at mir
  rwa [show T+(L-(t-T+1)) = t+3 by omega,show T+(t-T) = t by omega] at mir

theorem locked (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n t : Nat) (k : Int) (e : Edge σ a n (k,0) .south t) :
    (pair σ t).1 = (pair σ t).2 := by
  have eq := middle σ hb hr a n t k e
  rw [e.ports.1,e.ports.2] at eq
  generalize (pair σ t).1 = x at *
  generalize (pair σ t).2 = y at *
  cases x <;> cases y <;>
    simp [source,target,turn,turnLeft,turnRight,reflectCell,neighbour] at eq ⊢ <;> omega

theorem never_across (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n t : Nat) (k : Int) (e : Edge σ a n (k,0) .south t) :
    ¬ Across σ a n t := fun h => opposite σ a n t h (locked σ hb hr a n t k e)

theorem no_cover (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (k : Int) (vs : List Point) (sub : Sample σ a n (k,0) .south vs) :
    ¬ Covers vs := by
  intro cover
  obtain ⟨t,e,h⟩ := full_edge sub cover .left .right
  have same := locked σ hb hr a n t k e
  rw [h] at same
  contradiction

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync
