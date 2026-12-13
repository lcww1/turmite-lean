import TurmiteLean.Parity.OutwardPairs

/-! Excursions are measured from a fixed column or row, in the outward
direction for that line. The final excursion may continue past the gap.
Distinct chronological excursions can visit exactly the same cells. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion

def atClock (σ : SymbolField) (t : Nat) : Event := ((W σ t).cell,exitSide (W σ t))

/-- Signed distance from the departure line, positive on the far side. -/
def height (k : LineKey) (c : Cell) :=
  let x := match k.1 with
    | .horizontal => c.1
    | .vertical => c.2
  (-(orient k (x-k.2)))

/-- Clock j is the arrival back on the departure line. The far-side
departures are at clocks i+1 through j-1, with j-1 the return crossing. -/
def Excursion (σ : SymbolField) (k : LineKey) (i j : Nat) : Prop :=
  launch k (atClock σ i) = true ∧ i+3 ≤ j ∧
    (∀ v, i < v → v < j → 0 < height k (W σ v).cell) ∧
    height k (W σ j).cell = 0

private theorem step_size (σ : SymbolField) (k : LineKey) (j : Nat) :
    height k (W σ j).cell ≤ height k (W σ (j+1)).cell + 1 := by
  change height k (W σ j).cell ≤ height k (neighbour (W σ j).cell (exitSide (W σ j))) + 1
  obtain ⟨ax,z⟩ := k
  cases ax <;> cases exitSide (W σ j) <;> simp [height,orient,neighbour] <;> (repeat' split) <;> omega

/-- Launches always take a unit step away from the gate. The central
column uses the fixed westward convention for outward. -/
theorem launch_radius (k : LineKey) (e : Event) (h : launch k e = true) :
    radius (neighbour e.1 e.2) = radius e.1 + 1 := by
  obtain ⟨⟨x,y⟩,d⟩ := e
  have ⟨eq,sgn⟩ := of_decide_eq_true h
  subst k
  cases d <;> simp [orient,toward,axisKey,directionSign,neighbour,radius] at sgn ⊢ <;>
    (repeat' split at sgn) <;> omega

theorem first_two (σ : SymbolField) (k : LineKey) (i : Nat)
    (h : launch k (atClock σ i) = true) :
    height k (W σ i).cell = 0 ∧ height k (W σ (i+1)).cell = 1 ∧
      height k (W σ (i+2)).cell = 1 := by
  let c := (W σ i).cell
  let d := exitSide (W σ i)
  let r := rotorOf ((W σ (i+1)).symbols (W σ (i+1)).cell)
  change height k c = 0 ∧ height k (neighbour c d) = 1 ∧
      height k (neighbour (neighbour c d) (turn r d)) = 1
  change launch k (c,d) = true at h
  have ⟨eq,sgn⟩ := of_decide_eq_true h
  subst k
  generalize c = p at sgn ⊢
  generalize d = q at sgn ⊢
  obtain ⟨x,y⟩ := p
  have plus (z : Int) : z+1-z = 1 := by omega
  have minus (z : Int) : z-1-z = -1 := by omega
  cases q <;> cases r <;>
    simp [orient,toward,axisKey,directionSign,height,neighbour,turn,turnLeft,turnRight,plus,minus] at sgn ⊢ <;>
    (repeat' split) <;> omega

/-- The next launch at this cut must wait for the preceding excursion to
finish. The two time intervals may nest with excursions at other cuts. -/
theorem separates (σ : SymbolField) (k : LineKey) (i j : Nat) (lt : i < j)
    (first : launch k (atClock σ i) = true) (next : launch k (atClock σ j) = true) :
    ∃ v ≤ j, Excursion σ k i v := by
  have atj := (first_two σ k j next).1
  obtain ⟨v,⟨gt,back⟩,least⟩ := exists_least_nat
    (fun v => i < v ∧ height k (W σ v).cell ≤ 0) ⟨j,lt,Int.le_of_eq atj⟩
  have endBy : v ≤ j :=
    Nat.le_of_not_lt (fun h => least j h ⟨lt,Int.le_of_eq atj⟩)
  have positive (u : Nat) (lo : i < u) (hi : u < v) : 0 < height k (W σ u).cell := by
    have := least u hi
    omega
  have wait : i+3 ≤ v := by
    have two := first_two σ k i first
    by_cases eq : v = i+1
    · rw [eq] at back; omega
    by_cases eq : v = i+2
    · rw [eq] at back; omega
    omega
  have before := positive (v-1) (by omega) (by omega)
  have step := step_size σ k (v-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ v)] at step
  exact ⟨v,endBy,first,wait,positive,by omega⟩


/-- For this cut the first arrival back is unique. -/
theorem Excursion.unique {σ : SymbolField} {k : LineKey} {i u v : Nat}
    (first : Excursion σ k i u) (second : Excursion σ k i v) : u = v := by
  obtain ⟨_,early,holds,atEnd⟩ := first
  obtain ⟨_,later,through,back⟩ := second
  rcases Nat.lt_trichotomy u v with lt|eq|gt
  · have := through u (by omega) lt
    omega
  · exact eq
  · have := holds v (by omega) gt
    omega

theorem Excursion.disjoint {σ : SymbolField} {k : LineKey} {i j u v : Nat}
    (first : Excursion σ k i u) (second : Excursion σ k j v) (lt : i < j) : u ≤ j := by
  obtain ⟨w,le,earlier⟩ := separates σ k i j lt first.1 second.1
  rwa [first.unique earlier]

/-- A charged outward departure has an earlier launch on the very
same directed edge. That excursion has already closed. This statement
does not assume the charged departure itself gets back before the gap ends. -/
theorem charged_excursion (σ : SymbolField) (a i : Nat) (S : List Cell) (nd : S.Nodup)
    (k : LineKey) (hit : charged (W σ a).symbols S k (trace σ a i) (atClock σ (a+i)) = true) :
    launch k (atClock σ (a+i)) = true ∧
    radius (W σ (a+i+1)).cell = radius (W σ (a+i)).cell + 1 ∧
    ∃ j v, j < i ∧ v ≤ a+i ∧ atClock σ (a+j) = atClock σ (a+i) ∧
      Excursion σ k (a+j) v := by
  have app : trace σ a (i+1) = trace σ a i ++ [atClock σ (a+i)] := by
    rw [trace_append]; simp [atClock,trace]
  have key := physical_key σ a (i+1) (atClock σ (a+i)) (by rw [app]; simp)
  have fire := charge_launch _ S nd _ _ _ key hit
  refine ⟨fire,launch_radius _ _ fire,?_⟩
  have diff : book (W σ a).symbols S k (trace σ a (i+1)) ≠
      book (W σ a).symbols S k (trace σ a i) := by
    rw [app]
    intro same
    simp [charged,same] at hit
  have earlier : atClock σ (a+i) ∈ trace σ a i := prior_edge σ a i _ S k diff
  obtain ⟨j,bound,old⟩ := List.mem_iff_getElem.mp earlier
  have eq : atClock σ (a+j) = atClock σ (a+i) :=
    VisitOrder.trace_at σ a i j _ ((List.getElem?_eq_getElem bound).trans (congrArg some old))
  have lt : j < i := by rwa [trace_length] at bound
  obtain ⟨v,le,trip⟩ := separates σ k (a+j) (a+i) (by omega) (by rw [eq]; exact fire) fire
  exact ⟨j,v,lt,le,eq,trip⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion
