import TurmiteLean.Parity.LapPrefixRanges

/-! A concrete blank-walk plateau disproving the coefficient-one signed-pair bound. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.Example

private structure Cursor where
  cell : Cell
  heading : Side
  board : List (Cell × Symbol)

private def read (s : Cursor) (c : Cell) : Symbol := (s.board.lookup c).getD 0
private def exitDir (s : Cursor) := turn (rotorOf (read s s.cell)) s.heading
private def advance (s : Cursor) : Cursor :=
  ⟨neighbour s.cell (exitDir s), exitDir s, (s.cell, read s s.cell + 1) :: s.board⟩
private def start : Cursor := ⟨(0,0), .north, []⟩

private def after : Nat → Cursor → Cursor
  | 0, s => s
  | n+1, s => after n (advance s)

private def events : Nat → Cursor → List Event
  | 0, _ => []
  | n+1, s => (s.cell,exitDir s) :: events n (advance s)

private def Represents (s : Cursor) (w : WalkerState) : Prop :=
  s.cell = w.cell ∧ s.heading = w.heading ∧ ∀ c, read s c = w.symbols c

private theorem move_rep {s : Cursor} {w : WalkerState} (h : Represents s w) :
    Represents (advance s) (step w) := by
  obtain ⟨pos,dir,board⟩ := h
  have e : exitDir s = exitSide w := by simp [exitDir,exitSide,board,pos,dir]
  refine ⟨by simp [advance,step,pos,e], by simp [advance,step,e], ?_⟩
  intro c
  by_cases eq : c = w.cell
  · simp [advance,step,read,pos,eq,← board w.cell]
  · have ne : (c == w.cell) = false := beq_eq_false_iff_ne.mpr eq
    simp [advance,step,read,List.lookup_cons,pos,eq,ne,← board c]

private theorem after_rep {s : Cursor} (a n : Nat) (h : Represents s (W blank a)) :
    Represents (after n s) (W blank (a+n)) := by
  induction n generalizing a s with
  | zero => simpa [after] using h
  | succ n ih =>
    simpa [after,Nat.add_assoc,Nat.add_comm 1 n] using ih (a+1) (move_rep h)

private theorem events_eq {s : Cursor} (a n : Nat) (h : Represents s (W blank a)) :
    events n s = trace blank a n := by
  induction n generalizing a s with
  | zero => simp [events,trace]
  | succ n ih =>
    simp only [events,trace]
    rw [ih (a+1) (move_rep h)]
    simp [exitDir,exitSide,h.1,h.2.1,h.2.2]

private theorem initial_rep : Represents start (W blank 0) :=
  ⟨rfl,rfl,fun _ => rfl⟩

private def audit (opening block : List Event) (p q : Cell × Side) : Bool :=
  let sites := (opening.map Prod.fst).eraseDups
  sites.length == 64 && block.all (fun e => sites.contains e.1) &&
    p == ((0,0),.north) && q == ((0,0),.north) &&
    variation (failedEvents sites block) == 214 &&
    (sites.filter (fun c => c.1 == 1)).length == 8 &&
    net (.horizontal,1) (failedEvents sites block) == -34

private def pose (s : Cursor) : Cell × Side := (s.cell,s.heading)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem numeric :
    audit (events 332 start) (events 740 (after 332 start))
      (pose (after 332 start)) (pose (after 1072 start)) = true := by decide +kernel

/-- At clocks 332 and 1072 the blank walk returns to (0,N). Its opening
footprint has 64 cells, all 740 departures stay in it, and the failed pairs
have 214 units of signed traffic, or 107 pairs after line cancellation. Column 1 alone has a surplus of 17
west-going pairs across eight opening cells. -/
theorem plateau_64 :
    let L := ((trace blank 0 332).map Prod.fst).eraseDups
    L.length = 64 ∧ (∀ e ∈ trace blank 332 740, e.1 ∈ L) ∧
      AtOrigin (W blank 332) ∧ AtOrigin (W blank 1072) ∧
      variation (failedEvents L (trace blank 332 740)) = 214 ∧
      (L.filter (fun c => c.1 == 1)).length = 8 ∧
      net (.horizontal,1) (failedEvents L (trace blank 332 740)) = -34 := by
  have h := numeric
  have a := after_rep 0 332 initial_rep
  have b := after_rep 0 1072 initial_rep
  simp only [Nat.zero_add] at a b
  rw [events_eq 0 332 initial_rep, events_eq 332 740 a] at h
  simp [audit,pose,a.1,a.2.1,b.1,b.2.1,AtOrigin,and_assoc] at h ⊢
  exact h

open VisitOrder

-- Structurally recursive equations for the standard sort, so the finite
-- witness can be reduced in the kernel by decide.
private def mergeFuel (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | fuel+1, x :: xs, y :: ys =>
    if le x y then x :: mergeFuel le fuel xs (y::ys) else y :: mergeFuel le fuel (x::xs) ys

private theorem mergeFuel_eq (le : α → α → Bool) (fuel : Nat) (xs ys : List α)
    (enough : xs.length + ys.length ≤ fuel) : mergeFuel le fuel xs ys = xs.merge ys le := by
  induction fuel generalizing xs ys with
  | zero =>
    have hx : xs.length = 0 := by omega
    have hy : ys.length = 0 := by omega
    simp_all [mergeFuel]
  | succ f ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons y ys =>
        simp only [mergeFuel,List.merge]
        simp only [List.length_cons] at enough
        split <;> congr 1 <;> apply ih <;> simp <;> omega

private def sortFuel (le : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | fuel+1, x::y::xs =>
    let l := x::y::xs
    let halves := l.splitAt ((l.length+1)/2)
    mergeFuel le l.length (sortFuel le fuel halves.1) (sortFuel le fuel halves.2)

private theorem sortFuel_eq (le : α → α → Bool) (fuel : Nat) (xs : List α) (enough : xs.length ≤ fuel) :
    sortFuel le fuel xs = xs.mergeSort le := by
  induction fuel generalizing xs with
  | zero => simp_all [sortFuel]
  | succ f ih =>
    match xs with
    | [] | [_] => simp [sortFuel]
    | a::b::rest =>
      rw [sortFuel,List.mergeSort]
      simp only [List.MergeSort.Internal.splitInTwo,List.splitAt_eq]
      simp only [List.length_cons] at enough ⊢
      rw [ih _ (by simp; omega), ih _ (by simp; omega)]
      apply mergeFuel_eq
      simp; omega

private def orderAudit (opening block : List Event) : Bool :=
  let sites := (opening.map Prod.fst).eraseDups
  pairDefects sites block == 171 && alternatingBlocks sites block == 7 &&
    (sites.map (fun p => variation (failedEvents [p] block))).sum == 266 &&
    adjacentTraffic sites block == 238

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem numeric_order :
    orderAudit (events 332 start) (events 740 (after 332 start)) = true := by
  unfold orderAudit adjacentTraffic completionOrder
  conv => lhs; simp only [← sortFuel_eq _ _ _ (Nat.le_refl _)]
  decide +kernel

/-- On the 64-cell plateau even full cancellation at each individual site
leaves 133 pairs; disjoint consecutive completions on lines leave 119. -/
theorem plateau_64_visit_order :
    let L := ((trace blank 0 332).map Prod.fst).eraseDups
    let t := trace blank 332 740
    pairDefects L t = 171 ∧ alternatingBlocks L t = 7 ∧
      (L.map (fun p => variation (failedEvents [p] t))).sum = 266 ∧
      adjacentTraffic L t = 238 := by
  have h := numeric_order
  have a := after_rep 0 332 initial_rep
  rw [events_eq 0 332 initial_rep, events_eq 332 740 a] at h
  simpa [orderAudit,and_assoc] using h

private def gapAudit (prior opening block : List Event) (firstFresh nextFresh : Cell) : Bool :=
  let L := (opening.map Prod.fst).eraseDups
  L.length == 64 && !(prior.map Prod.fst).contains firstFresh &&
    block.all (fun e => L.contains e.1) && !L.contains nextFresh &&
    variation (failedEvents L block) == 222 && adjacentTraffic L block == 262 &&
    bestAdjacentTraffic L block == 242

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem numeric_gap :
    gapAudit (events 311 start) (events 312 start) (events 799 (after 312 start))
      (after 311 start).cell (after 1111 start).cell = true := by
  unfold gapAudit bestAdjacentTraffic adjacentTraffic completionOrder
  conv => lhs; simp only [← sortFuel_eq _ _ _ (Nat.le_refl _)]
  decide +kernel

/-- The actual discovery gap [312,1111) defeats fixed line alignment:
131 pairs remain on 64 opening cells. Choosing the better alignment on
each line leaves 121 and full line cancellation leaves 111. -/
theorem gap_64_alignment :
    let L := ((trace blank 0 312).map Prod.fst).eraseDups
    let t := trace blank 312 799
    L.length = 64 ∧ (W blank 311).cell ∉ (trace blank 0 311).map Prod.fst ∧
      (∀ e ∈ t, e.1 ∈ L) ∧ (W blank 1111).cell ∉ L ∧
      variation (failedEvents L t) = 222 ∧ adjacentTraffic L t = 262 ∧
      bestAdjacentTraffic L t = 242 := by
  have h := numeric_gap
  have a := after_rep 0 311 initial_rep
  have b := after_rep 0 312 initial_rep
  have c := after_rep 0 1111 initial_rep
  simp only [Nat.zero_add] at a b c
  rw [events_eq 0 311 initial_rep, events_eq 0 312 initial_rep, events_eq 312 799 b, a.1, c.1] at h
  simpa [gapAudit,and_assoc] using h

open CutSurplus

private def cutAudit (opening block : List Event) : Bool :=
  let L := (opening.map Prod.fst).eraseDups
  let g := fun k => gradient k block
  let u := fun k => net k (tailEvents L block)
  lineVariation L g == 240 && lineVariation L u == 44 &&
    ((footprintLines L).map (fun k => overlap (g k) (u k))).sum == 35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem numeric_cuts : cutAudit (events 332 start) (events 740 (after 332 start)) = true := by
  decide +kernel

/-- On the 64-cell plateau the cut variation alone exceeds 2m.
Overlap makes the exact doubled surplus 240 + 44 - 2*35 = 214. -/
theorem plateau_64_cut_balance :
    let L := ((trace blank 0 332).map Prod.fst).eraseDups
    let t := trace blank 332 740
    let g := fun k => gradient k t
    let u := fun k => net k (tailEvents L t)
    lineVariation L g = 240 ∧ lineVariation L u = 44 ∧
      ((footprintLines L).map (fun k => overlap (g k) (u k))).sum = 35 := by
  have h := numeric_cuts
  rw [events_eq 0 332 initial_rep, events_eq 332 740 (after_rep 0 332 initial_rep)] at h
  simpa [cutAudit,and_assoc] using h

private def rangeAudit (opening block : List Event) : Bool :=
  let L := (opening.map Prod.fst).eraseDups
  (block.map Prod.fst).eraseDups.length == 64 && LapRanges.totalRange (footprintLines L) block == 276

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem numeric_range :
    rangeAudit (events 312 start) (events 799 (after 312 start)) = true := by decide +kernel

/-- The range budget itself fails on this genuine discovery gap, even
though all of its signed-pair surpluses fit in the original 128-pair budget. -/
theorem gap_64_range_excess :
    let L := ((trace blank 0 312).map Prod.fst).eraseDups
    let t := trace blank 312 799
    let s := (t.map Prod.fst).eraseDups.length
    L.length = 64 ∧ s = 64 ∧ LapRanges.totalRange (footprintLines L) t = 276 ∧
      2*L.length < s + LapRanges.totalRange (footprintLines L) t / 2 := by
  have h := numeric_range
  rw [events_eq 0 312 initial_rep,events_eq 312 799 (after_rep 0 312 initial_rep)] at h
  have counts := gap_64_alignment.1
  simp only [rangeAudit,Bool.and_eq_true,beq_iff_eq] at h
  dsimp only
  exact ⟨counts,h.1,h.2,by omega⟩

end TurmiteLean.Parity.PairedDepartureBudget.Example
