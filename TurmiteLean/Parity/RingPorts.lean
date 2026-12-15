import TurmiteLean.Parity.RingLegs

/-! The checkerboard orients every physical edge. One direction can
be insufficient even if all accessible edges in that direction are used. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring

/-- At z, true means arriving from the first ring, false leaving for it. -/
def port (B : List Cell) (arrive : Bool) (z : Cell) :=
  [Side.north,.east,.south,.west].any fun d =>
    B.contains (neighbour z d) && (entryB (oddColour z) d == arrive)

/-- A step from B to z or back during the gap. -/
def Used (σ : SymbolField) (a n : Nat) (arrive : Bool) (z : Cell) :=
  ∃ t, a ≤ t ∧ t+1 < a+n ∧
    if arrive then Boundary (departureCount σ a n) (W σ t).cell ∧ (W σ (t+1)).cell = z
    else (W σ t).cell = z ∧ Boundary (departureCount σ a n) (W σ (t+1)).cell

private theorem exit_axis (σ : SymbolField) (t : Nat) :
    entryB (oddColour (W σ t).cell) (exitSide (W σ t)) = false := by
  have out (b : Bool) (h : Side) (r : Rotor) :
      entryB b h.opposite = true → entryB b (turn r h) = false := by
    cases b <;> cases h <;> cases r <;> decide
  exact out _ _ _ (arrival_W σ t)

/-- A geometric test that does not require the trip decomposition. -/
theorem used_port (σ : SymbolField) (a n : Nat) (B : List Cell)
    (front : ∀ c, c ∈ B ↔ Boundary (departureCount σ a n) c)
    (arrive : Bool) (z : Cell) (used : Used σ a n arrive z) :
    port B arrive z = true := by
  obtain ⟨t,_,_,side⟩ := used
  have all (d : Side) : d ∈ [Side.north,.east,.south,.west] := by cases d <;> simp
  apply List.any_eq_true.mpr
  cases arrive with
  | true =>
    obtain ⟨b,rfl⟩ := side
    refine ⟨_,all (W σ (t+1)).heading.opposite,?_⟩
    have arr : entryB (oddColour (W σ (t+1)).cell) (W σ (t+1)).heading.opposite = true :=
      arrival_W σ _
    simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq]
    rw [← W_pred_cell σ t]
    exact ⟨(front _).mpr b,arr⟩
  | false =>
    obtain ⟨rfl,b⟩ := side
    refine ⟨_,all (exitSide (W σ t)),?_⟩
    simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq]
    exact ⟨(front _).mpr b,exit_axis σ t⟩

/-- Every qualifying end uses the corresponding orientation. -/
theorem end_used {σ : SymbolField} {a n s : Nat} {b : Bool} {z : Cell}
    (h : EndSite σ a n s b z) : Used σ a n (!b) z := by
  obtain ⟨v,t,p,l,r,rfl,_,_,leg⟩ := h
  have := p.start
  have := p.stop
  cases b
  · refine ⟨t-1,by omega,by omega,leg (t-1) (by simp; omega),?_⟩
    rw [show t-1+1 = t by omega]
  · exact ⟨t,by omega,by omega,rfl,leg (t+1) (by simp; omega)⟩

/-- Count all inaccessible sites against the second-ring pool,
including sites observed on trips in the opposite direction. -/
theorem one_direction (σ : SymbolField) (a n : Nat) (B : List Cell)
    (front : ∀ c, c ∈ B ↔ Boundary (departureCount σ a n) c)
    (arrive : Bool) (xs zs : List Cell) (nd : xs.Nodup) (unique : zs.Nodup)
    (targets : xs ⊆ ring σ a n true) (other : zs ⊆ ring σ a n true)
    (used : ∀ z ∈ xs, Used σ a n arrive z) :
    xs.length + (zs.filter fun z => !port B arrive z).length ≤ (ring σ a n true).length := by
  rw [← List.length_append]
  refine List.Nodup.length_le_of_subset (List.nodup_append.mpr ⟨nd,unique.filter _,?_⟩) ?_
  · intro x hx z hz eq
    subst z
    have yes := used_port σ a n B front arrive x (used x hx)
    simp [yes] at hz
  · intro z h
    rcases List.mem_append.mp h with l|r
    · exact targets l
    · exact other (List.mem_filter.mp r).1

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring
