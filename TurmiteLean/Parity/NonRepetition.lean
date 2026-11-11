import TurmiteLean.Parity.IntervalVisits
import TurmiteLean.Parity.ExtremalCell

/-!
# Extremal-cell non-repetition of the actual walk (A0, A1)

Item 3 of the m6-return-separation commission (`docs/m6_return_separation_instruction_verbatim.md`). Throughout,
`σ₀` is an ARBITRARY start field and the walk is the actual execution `W σ₀` (`Returns.lean`). `Arrival` is
derived, not assumed: `arrival_W` obtains it at every time from the initial state (`arrival_initial`) and its
preservation (`arrival_run`, `Walker.lean`). No statement here is made for an arbitrary `WalkerState`.

Fix a < b with equal head cell and heading at a and b. The actual footprint `walkFootprint σ₀ a b` lists the
head cells at the times a, …, b − 1; it is nonempty (`walkFootprint_ne_nil`, derived from a < b) and contains
the cell at every time n with a ≤ n < b (`cell_mem_walkFootprint`) — and the closing arrival's cell, which is
the cell at time a. `exists_topRight` selects its top-right cell c; the north and east neighbours of c are not
in the footprint. The forced heading and rotor at EVERY visit n ∈ [a, b) to c (`extremal_visit_forced`) come
from three facts:
* the predecessor: the walker came from `neighbour c (heading n).opposite` (`W_pred_cell`, the move rule read
  backwards). For n > a this is the cell at n − 1 (`pred_mem_walkFootprint_later`); for the visit at time a it
  is taken at the CLOSING arrival, as the cell at b − 1 (`pred_mem_walkFootprint_start`, with cell b = cell a
  and heading b = heading a). No time before a is used, so a = 0 needs no special case
  (`start_state_no_return` states A0 there), and the extremal cell may be the initial head cell
  (`extremal_visit_forced_start`);
* the exit: the walker goes to `neighbour c (exitSide …)`, the cell at n + 1, a footprint cell both when
  n + 1 < b and at the last departure, n + 1 = b, whose arrival is the closing arrival
  (`succ_mem_walkFootprint`);
* the conventions, as the finite table `corner_forced` (checked by `decide`): `Arrival` allows the headings
  north and south at an even cell (`oddColour` false; its entry sides are north and south) and east and west
  at an odd cell; north raises the second coordinate and east the first. If neither the cell come from nor the
  cell gone to is the north or the east neighbour, the heading is north and the rotor read is left at an even
  cell, and the heading is east and the rotor read is right at an odd cell.

Counting (`extremal_cell_visits`, the extremal-cell result): by VISITS (`W_symbols_interval`) the symbol of c
changes only by the departures from c, so successive visits read s, s + 1, s + 2, … for s the symbol at time a;
three visits would read s, s + 1 and s + 2, which never share a rotor (`no_three_same_rotor`), so c is visited
once or twice (`exists_departure_with_count` picks the visits).

* `core_state_no_repeat` (A0, the commissioned statement, verbatim from Appendix B of
  `docs/m6_actual_return_collisions_report.md`): the walk never repeats its core state — this is non-repetition
  of the core state (symbols, cell, heading), not of counters: the symbol of c moves by 1 or 2. A0 has no
  block-alignment, finiteness, visited-set, certificate or endpoint rotor-equality hypothesis.
* `extremal_single_visit` (A1, verbatim from Appendix B): with equal rotor fields at a and b, some cell is
  occupied exactly once in the interval, from an even symbol, and gains exactly 1 — two visits would switch
  its rotor (`rotorOf_add_two`, `switchRotor_ne`), and one visit keeps it only from an even symbol
  (`parity_zero_of_rotor_add_one`).

Nothing here evaluates the walk. Not formalised here: any bound on the duration of an interval, the
convex-corner avoidance deduction, any statement about determination or about collisions.
-/

namespace TurmiteLean.Parity

/-- **Arrival on the actual walk**, derived from the initial state and its preservation by the step. -/
theorem arrival_W : ∀ (σ₀ : SymbolField) (n : Nat), Arrival (W σ₀ n) :=
  fun σ₀ n => arrival_run n _ (arrival_initial σ₀ emptyVisited zeroCounters)

/-- The actual footprint of the times `a, …, b − 1`: the head cells of the actual walk at those times. -/
def walkFootprint (σ₀ : SymbolField) (a b : Nat) : List Cell :=
  (List.range (b - a)).map (fun k => (W σ₀ (a + k)).cell)

/-- Membership in the actual footprint. -/
theorem mem_walkFootprint (σ₀ : SymbolField) (a b : Nat) (x : Cell) :
    x ∈ walkFootprint σ₀ a b ↔ ∃ k, k < b - a ∧ (W σ₀ (a + k)).cell = x := by
  show x ∈ (List.range (b - a)).map (fun k => (W σ₀ (a + k)).cell) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, he⟩
    exact ⟨k, List.mem_range.mp hk, he⟩
  · rintro ⟨k, hk, he⟩
    exact ⟨k, List.mem_range.mpr hk, he⟩

/-- The head cell at every time `n` with `a ≤ n < b` is in the footprint. -/
theorem cell_mem_walkFootprint (σ₀ : SymbolField) (a b n : Nat) (han : a ≤ n) (hnb : n < b) :
    (W σ₀ n).cell ∈ walkFootprint σ₀ a b := by
  rw [mem_walkFootprint]
  have e : a + (n - a) = n := by omega
  exact ⟨n - a, by omega, by rw [e]⟩

/-- The footprint of a nonempty interval is nonempty (derived, not assumed). -/
theorem walkFootprint_ne_nil (σ₀ : SymbolField) (a b : Nat) (hab : a < b) : walkFootprint σ₀ a b ≠ [] := by
  intro h0
  have hm := cell_mem_walkFootprint σ₀ a b a (Nat.le_refl a) hab
  rw [h0] at hm
  cases hm

/-- The move rule read backwards: the cell at time `n` is the neighbour of the cell at time `n + 1` opposite
its heading (the walker entered through `heading.opposite`). -/
theorem W_pred_cell (σ₀ : SymbolField) (n : Nat) :
    (W σ₀ n).cell = neighbour (W σ₀ (n + 1)).cell (W σ₀ (n + 1)).heading.opposite :=
  (congrArg HalfEdge.cell (cross_involutive (⟨(W σ₀ n).cell, exitSide (W σ₀ n)⟩ : LatticeHalfEdge))).symm

/-- The visit at time `a`: the cell it came from is taken at the CLOSING arrival — it is the cell at time
`b − 1`, a footprint cell, because cell and heading at `b` equal those at `a`. No time before `a` is used. -/
theorem pred_mem_walkFootprint_start (σ₀ : SymbolField) (a b : Nat) (hab : a < b)
    (hcell : (W σ₀ a).cell = (W σ₀ b).cell) (hhead : (W σ₀ a).heading = (W σ₀ b).heading) :
    neighbour (W σ₀ a).cell (W σ₀ a).heading.opposite ∈ walkFootprint σ₀ a b := by
  have e := W_pred_cell σ₀ (b - 1)
  have hb1 : b - 1 + 1 = b := by omega
  rw [hb1, ← hcell, ← hhead] at e
  rw [← e]
  exact cell_mem_walkFootprint σ₀ a b (b - 1) (by omega) (by omega)

/-- A visit at a later time `n`, `a < n < b`: the cell it came from is the cell at time `n − 1`. -/
theorem pred_mem_walkFootprint_later (σ₀ : SymbolField) (a b n : Nat) (han : a < n) (hnb : n < b) :
    neighbour (W σ₀ n).cell (W σ₀ n).heading.opposite ∈ walkFootprint σ₀ a b := by
  have e := W_pred_cell σ₀ (n - 1)
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at e
  rw [← e]
  exact cell_mem_walkFootprint σ₀ a b (n - 1) (by omega) (by omega)

/-- The exit of a visit at time `n`, `a ≤ n < b`: the cell gone to is a footprint cell, also at the last
departure `n + 1 = b`, whose arrival is the closing arrival at the cell of time `a`. -/
theorem succ_mem_walkFootprint (σ₀ : SymbolField) (a b n : Nat) (hcell : (W σ₀ a).cell = (W σ₀ b).cell)
    (han : a ≤ n) (hnb : n < b) : (W σ₀ (n + 1)).cell ∈ walkFootprint σ₀ a b := by
  rcases Nat.lt_or_ge (n + 1) b with h | h
  · exact cell_mem_walkFootprint σ₀ a b (n + 1) (by omega) h
  · have e : n + 1 = b := by omega
    rw [e, ← hcell]
    exact cell_mem_walkFootprint σ₀ a b a (Nat.le_refl a) (by omega)

/-- The checkerboard colour and direction conventions as a finite table: on the arrival class, if the walker
neither came from nor goes to the north or the east neighbour, its heading is north at an even cell and east
at an odd one, and the rotor read is left at an even cell and right at an odd one. -/
theorem corner_forced : ∀ (odd : Bool) (h : Side) (r : Rotor), entryB odd h.opposite = true →
    h.opposite ≠ Side.north → h.opposite ≠ Side.east → turn r h ≠ Side.north → turn r h ≠ Side.east →
    h = (if odd then Side.east else Side.north) ∧ r = (if odd then Rotor.right else Rotor.left) := by
  intro odd h r
  cases odd <;> cases h <;> cases r <;> decide

/-- Three consecutive visits would read `s`, `s + 1` and `s + 2`, which never share a rotor. -/
theorem no_three_same_rotor : ∀ (s : Symbol) (r : Rotor),
    ¬ (rotorOf (s + increment 0) = r ∧ rotorOf (s + increment 1) = r ∧ rotorOf (s + increment 2) = r) := by
  intro s r
  cases r <;> revert s <;> decide

/-- One or two increments always change a symbol. -/
theorem symbol_add_increment_ne : ∀ s : Symbol, s + increment 1 ≠ s ∧ s + increment 2 ≠ s := by
  decide

/-- A single increment keeps the rotor only from an even symbol. -/
theorem parity_zero_of_rotor_add_one : ∀ s : Symbol, rotorOf (s + increment 1) = rotorOf s → parity s = 0 := by
  decide

/-- The increment of one visit is the symbol `1`. -/
theorem increment_one : (increment 1 : Symbol) = 1 := by decide

/-- **The forced heading and rotor at every visit to the extremal cell.** For a < b with equal head cell and
heading at a and b, and a cell `c` whose north and east neighbours are outside the footprint, every visit to
`c` at a time `n ∈ [a, b)` has heading north and reads a left rotor at an even `c`, and has heading east and
reads a right rotor at an odd `c`. -/
theorem extremal_visit_forced (σ₀ : SymbolField) (a b : Nat)
    (hcell : (W σ₀ a).cell = (W σ₀ b).cell) (hhead : (W σ₀ a).heading = (W σ₀ b).heading)
    (c : Cell) (hN : neighbour c Side.north ∉ walkFootprint σ₀ a b)
    (hE : neighbour c Side.east ∉ walkFootprint σ₀ a b)
    (n : Nat) (han : a ≤ n) (hnb : n < b) (hn : (W σ₀ n).cell = c) :
    (W σ₀ n).heading = (if oddColour c then Side.east else Side.north) ∧
      rotorOf ((W σ₀ n).symbols c) = (if oddColour c then Rotor.right else Rotor.left) := by
  have harr : entryB (oddColour (W σ₀ n).cell) (W σ₀ n).heading.opposite = true := arrival_W σ₀ n
  rw [hn] at harr
  have hpred : neighbour c (W σ₀ n).heading.opposite ∈ walkFootprint σ₀ a b := by
    rcases Nat.eq_or_lt_of_le han with h0 | h0
    · rw [← h0] at hn ⊢
      rw [← hn]
      exact pred_mem_walkFootprint_start σ₀ a b (by omega) hcell hhead
    · rw [← hn]
      exact pred_mem_walkFootprint_later σ₀ a b n h0 hnb
  have hsucc : neighbour c (turn (rotorOf ((W σ₀ n).symbols c)) (W σ₀ n).heading) ∈ walkFootprint σ₀ a b := by
    have hs := succ_mem_walkFootprint σ₀ a b n hcell han hnb
    have e : (W σ₀ (n + 1)).cell =
        neighbour (W σ₀ n).cell (turn (rotorOf ((W σ₀ n).symbols (W σ₀ n).cell)) (W σ₀ n).heading) := rfl
    rw [e, hn] at hs
    exact hs
  exact corner_forced (oddColour c) (W σ₀ n).heading (rotorOf ((W σ₀ n).symbols c)) harr
    (fun e => hN (e ▸ hpred)) (fun e => hE (e ▸ hpred)) (fun e => hN (e ▸ hsucc)) (fun e => hE (e ▸ hsucc))

/-- The extremal cell may be the initial head cell: the visit at time `a` itself is forced as well, its
predecessor taken at the closing arrival. -/
theorem extremal_visit_forced_start (σ₀ : SymbolField) (a b : Nat) (hab : a < b)
    (hcell : (W σ₀ a).cell = (W σ₀ b).cell) (hhead : (W σ₀ a).heading = (W σ₀ b).heading)
    (hN : neighbour (W σ₀ a).cell Side.north ∉ walkFootprint σ₀ a b)
    (hE : neighbour (W σ₀ a).cell Side.east ∉ walkFootprint σ₀ a b) :
    (W σ₀ a).heading = (if oddColour (W σ₀ a).cell then Side.east else Side.north) ∧
      rotorOf ((W σ₀ a).symbols (W σ₀ a).cell) =
        (if oddColour (W σ₀ a).cell then Rotor.right else Rotor.left) :=
  extremal_visit_forced σ₀ a b hcell hhead (W σ₀ a).cell hN hE a (Nat.le_refl a) hab rfl

/-- **The extremal-cell result.** For a < b with equal head cell and heading at a and b, the top-right cell
`c` of the actual footprint is a footprint cell whose north and east neighbours are not, the heading and the
rotor read at every visit to `c` in `[a, b)` are forced, and `c` is visited (departed from) once or twice. -/
theorem extremal_cell_visits : ∀ (σ₀ : SymbolField) (a b : Nat), a < b →
    (W σ₀ a).cell = (W σ₀ b).cell → (W σ₀ a).heading = (W σ₀ b).heading →
    ∃ c : Cell, c ∈ walkFootprint σ₀ a b ∧
      neighbour c Side.north ∉ walkFootprint σ₀ a b ∧ neighbour c Side.east ∉ walkFootprint σ₀ a b ∧
      (∀ n, a ≤ n → n < b → (W σ₀ n).cell = c →
        (W σ₀ n).heading = (if oddColour c then Side.east else Side.north) ∧
        rotorOf ((W σ₀ n).symbols c) = (if oddColour c then Rotor.right else Rotor.left)) ∧
      ((List.range (b - a)).countP (fun k => decide ((W σ₀ (a + k)).cell = c)) = 1 ∨
       (List.range (b - a)).countP (fun k => decide ((W σ₀ (a + k)).cell = c)) = 2) := by
  intro σ₀ a b hab hcell hhead
  obtain ⟨c, hcmem, -, -, hN, hE⟩ :=
    exists_topRight (walkFootprint σ₀ a b) (walkFootprint_ne_nil σ₀ a b hab)
  have hforced : ∀ n, a ≤ n → n < b → (W σ₀ n).cell = c →
      (W σ₀ n).heading = (if oddColour c then Side.east else Side.north) ∧
      rotorOf ((W σ₀ n).symbols c) = (if oddColour c then Rotor.right else Rotor.left) :=
    fun n han hnb hn => extremal_visit_forced σ₀ a b hcell hhead c hN hE n han hnb hn
  refine ⟨c, hcmem, hN, hE, hforced, ?_⟩
  change departureCount σ₀ a (b - a) c = 1 ∨ departureCount σ₀ a (b - a) c = 2
  have hpos : 0 < departureCount σ₀ a (b - a) c := by
    obtain ⟨k, hk, he⟩ := (mem_walkFootprint σ₀ a b c).mp hcmem
    exact departureCount_pos σ₀ a (b - a) c k hk he
  rcases Nat.lt_or_ge 2 (departureCount σ₀ a (b - a) c) with h3 | h3
  · exfalso
    obtain ⟨k0, hk0, hc0, hd0⟩ := exists_departure_with_count σ₀ a c (b - a) 0 (by omega)
    obtain ⟨k1, hk1, hc1, hd1⟩ := exists_departure_with_count σ₀ a c (b - a) 1 (by omega)
    obtain ⟨k2, hk2, hc2, hd2⟩ := exists_departure_with_count σ₀ a c (b - a) 2 h3
    have r0 := (hforced (a + k0) (by omega) (by omega) hc0).2
    have r1 := (hforced (a + k1) (by omega) (by omega) hc1).2
    have r2 := (hforced (a + k2) (by omega) (by omega) hc2).2
    have v0 := W_symbols_interval σ₀ a k0 c
    have v1 := W_symbols_interval σ₀ a k1 c
    have v2 := W_symbols_interval σ₀ a k2 c
    change (W σ₀ (a + k0)).symbols c = (W σ₀ a).symbols c + increment (departureCount σ₀ a k0 c) at v0
    change (W σ₀ (a + k1)).symbols c = (W σ₀ a).symbols c + increment (departureCount σ₀ a k1 c) at v1
    change (W σ₀ (a + k2)).symbols c = (W σ₀ a).symbols c + increment (departureCount σ₀ a k2 c) at v2
    rw [v0, hd0] at r0
    rw [v1, hd1] at r1
    rw [v2, hd2] at r2
    exact no_three_same_rotor ((W σ₀ a).symbols c) _ ⟨r0, r1, r2⟩
  · omega

/-- **A0.** The actual walk never repeats its core state (symbols, cell, heading): for a < b with equal head
cell and heading, the symbol fields differ. Any start field; no block-alignment, finiteness, visited-set,
certificate or endpoint rotor-equality hypothesis. -/
theorem core_state_no_repeat : ∀ (σ₀ : SymbolField) (a b : Nat), a < b →
    (W σ₀ a).cell = (W σ₀ b).cell →
    (W σ₀ a).heading = (W σ₀ b).heading →
    (W σ₀ a).symbols ≠ (W σ₀ b).symbols := by
  intro σ₀ a b hab hcell hhead hsym
  obtain ⟨c, -, -, -, -, hm⟩ := extremal_cell_visits σ₀ a b hab hcell hhead
  have v := W_symbols_interval σ₀ a (b - a) c
  have hb : a + (b - a) = b := by omega
  rw [hb, ← congrFun hsym c] at v
  rcases hm with h1 | h2
  · rw [h1] at v
    exact (symbol_add_increment_ne ((W σ₀ a).symbols c)).1 v.symm
  · rw [h2] at v
    exact (symbol_add_increment_ne ((W σ₀ a).symbols c)).2 v.symm

/-- **A1.** With equal rotor fields at a and b (and equal head cell and heading), some cell is occupied exactly
once in the interval, its symbol at time a is even, and its symbol at time b is its symbol at time a plus one. -/
theorem extremal_single_visit : ∀ (σ₀ : SymbolField) (a b : Nat), a < b → (W σ₀ a).cell = (W σ₀ b).cell →
    (W σ₀ a).heading = (W σ₀ b).heading →
    (∀ x, rotorOf ((W σ₀ b).symbols x) = rotorOf ((W σ₀ a).symbols x)) →
    ∃ c : Cell, (W σ₀ b).symbols c = (W σ₀ a).symbols c + 1 ∧ parity ((W σ₀ a).symbols c) = 0 ∧
      (List.range (b - a)).countP (fun k => decide ((W σ₀ (a + k)).cell = c)) = 1 := by
  intro σ₀ a b hab hcell hhead hrot
  obtain ⟨c, -, -, -, -, hm⟩ := extremal_cell_visits σ₀ a b hab hcell hhead
  have v := W_symbols_interval σ₀ a (b - a) c
  have hb : a + (b - a) = b := by omega
  rw [hb] at v
  have hr := hrot c
  rcases hm with h1 | h2
  · rw [h1] at v
    rw [v] at hr
    refine ⟨c, ?_, parity_zero_of_rotor_add_one _ hr, h1⟩
    rw [v, increment_one]
  · rw [h2] at v
    rw [v, rotorOf_add_two] at hr
    exact absurd hr (switchRotor_ne _)

/-- **A0 at a = 0.** The actual walk never returns to its start state: at a positive time with the head at the
origin heading north, the symbol field differs from the start field. -/
theorem start_state_no_return : ∀ (σ₀ : SymbolField) (b : Nat), 0 < b → (W σ₀ b).cell = (0, 0) →
    (W σ₀ b).heading = Side.north → (W σ₀ b).symbols ≠ σ₀ :=
  fun σ₀ b hb hc hh he => core_state_no_repeat σ₀ 0 b hb hc.symm hh.symm he.symm

end TurmiteLean.Parity
