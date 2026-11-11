import TurmiteLean.Parity.NonRepetition

/-!
# The prescribed-corner visit lemma on the actual walk

Item 3 of the m6-corner-avoidance commission (`docs/m6_corner_avoidance_instruction_verbatim.md`): the reviewed
forced-heading argument of `NonRepetition.lean` (`extremal_visit_forced`, `extremal_cell_visits`) generalised to
each of the four corner orientations, for a PRESCRIBED cell `c`, universally quantified in every statement.
Throughout, `σ₀` is an ARBITRARY start field and the walk is the actual execution `W σ₀`. A closed-pose interval
is a pair a, b with equal head cell and heading at a and b; its actual footprint is the reviewed
`walkFootprint σ₀ a b`, the head cells at the times a, …, b − 1 (the closing arrival at time b is not a departure
and is not listed; its cell is the cell at time a).

* `corner_forced_table`: the direction tables of ALL FOUR orientations, established from the existing conventions
  (`entryB`, `Side.opposite`, `turn`) as four closed finite computations checked by `decide`; no rotated or
  mirrored walk is assumed. With the neighbours on the excluded pair absent, the forced heading and rotor read
  are: north/east — heading north, rotor left at an even cell; heading east, rotor right at an odd cell;
  east/south — south, right | east, left; south/west — south, left | west, right; west/north — north, right |
  west, left (even | odd). `corner_forced_unique` states the same for a general adjacent pair in uniqueness form.
* `visit_avoids_absent_side`: at a visit n ∈ [a, b) to `c`, the walker neither came from nor leaves through a side
  whose neighbour is absent from the footprint. The visit at time a is handled through the predecessor of the
  CLOSING arrival (`pred_mem_walkFootprint_start`: the cell at time b − 1; no time before a is used), a later
  visit through the cell at time n − 1 (`pred_mem_walkFootprint_later`); the exit cell is a footprint cell, also
  at the last departure n + 1 = b, whose arrival is the closing arrival (`succ_mem_walkFootprint`).
* `corner_visit_forced_table`: the forced heading and rotor read at every visit to the prescribed corner, for each
  of the four orientations; `Arrival` is derived from the actual walk (`arrival_W`), not assumed.
* `corner_visit_reads_agree`, `corner_visit_count`, `corner_cell_visits`: if the prescribed corner is visited in
  the interval, all its rotor reads are equal and its departure count `departureCount σ₀ a (b - a) c` is one or
  two. The count is of the departures at the times a, …, b − 1: the closing arrival is EXCLUDED by the definition
  of `departureCount`. Reused: `W_symbols_interval`, `exists_departure_with_count`, `departureCount_pos`,
  `mem_walkFootprint`, `no_three_same_rotor`.
* `departureCount_add`: the one count identity needed later, an exact identity of natural numbers derived from the
  definition of `departureCount` by induction through `departureCount_succ_of_eq` and `departureCount_succ_of_ne`.

The existential top-right cell of the reviewed lemmas is not used: every statement here is about the prescribed
cell. Nothing here evaluates the walk: every statement quantifies over the start field and the times.
-/

namespace TurmiteLean.Parity

/-- **The direction tables of the four corner orientations**, from the checkerboard colour and direction
conventions alone (four closed finite computations): on the arrival class, if the walker neither came from nor
goes to either side of an excluded adjacent pair, its heading and rotor read are forced, as listed per pair. -/
theorem corner_forced_table : ∀ (odd : Bool) (h : Side) (r : Rotor), entryB odd h.opposite = true →
    (h.opposite ≠ Side.north → h.opposite ≠ Side.east → turn r h ≠ Side.north → turn r h ≠ Side.east →
      h = (if odd then Side.east else Side.north) ∧ r = (if odd then Rotor.right else Rotor.left)) ∧
    (h.opposite ≠ Side.east → h.opposite ≠ Side.south → turn r h ≠ Side.east → turn r h ≠ Side.south →
      h = (if odd then Side.east else Side.south) ∧ r = (if odd then Rotor.left else Rotor.right)) ∧
    (h.opposite ≠ Side.south → h.opposite ≠ Side.west → turn r h ≠ Side.south → turn r h ≠ Side.west →
      h = (if odd then Side.west else Side.south) ∧ r = (if odd then Rotor.right else Rotor.left)) ∧
    (h.opposite ≠ Side.west → h.opposite ≠ Side.north → turn r h ≠ Side.west → turn r h ≠ Side.north →
      h = (if odd then Side.west else Side.north) ∧ r = (if odd then Rotor.left else Rotor.right)) := by
  intro odd h r he
  refine ⟨?_, ?_, ?_, ?_⟩ <;> revert he <;> cases odd <;> cases h <;> cases r <;> decide

/-- **Uniqueness form**: for a general adjacent pair `s`, `t` (distinct, not opposite), two (heading, rotor) pairs
of the arrival class that neither come from nor go to `s` or `t` coincide (a closed finite table). -/
theorem corner_forced_unique : ∀ (s t : Side) (odd : Bool) (h h' : Side) (r r' : Rotor), s ≠ t → s ≠ t.opposite →
    entryB odd h.opposite = true → h.opposite ≠ s → h.opposite ≠ t → turn r h ≠ s → turn r h ≠ t →
    entryB odd h'.opposite = true → h'.opposite ≠ s → h'.opposite ≠ t → turn r' h' ≠ s → turn r' h' ≠ t →
    h = h' ∧ r = r' := by
  intro s t odd h h' r r'
  cases s <;> cases t <;> cases odd <;> cases h <;> cases h' <;> cases r <;> cases r' <;> decide

/-- **The geometric core**: at a visit to `c` at a time `n ∈ [a, b)` of a closed-pose interval, if the neighbour
of `c` on the side `u` is absent from the footprint, the walker did not come from `u` and does not leave through
`u`. The visit at time `a` takes its predecessor at the closing arrival (the cell at time `b − 1`). -/
theorem visit_avoids_absent_side : ∀ (σ₀ : SymbolField) (a b : Nat), (W σ₀ a).cell = (W σ₀ b).cell → (W σ₀ a).heading = (W σ₀ b).heading →
    ∀ (c : Cell) (u : Side), neighbour c u ∉ walkFootprint σ₀ a b →
    ∀ (n : Nat), a ≤ n → n < b → (W σ₀ n).cell = c →
      (W σ₀ n).heading.opposite ≠ u ∧ turn (rotorOf ((W σ₀ n).symbols c)) (W σ₀ n).heading ≠ u := by
  intro σ₀ a b hcell hhead c u hu n han hnb hn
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
  exact ⟨fun e => hu (e ▸ hpred), fun e => hu (e ▸ hsucc)⟩

/-- **The prescribed-corner visit lemma, four orientations**: at every visit `n ∈ [a, b)` to the prescribed cell
`c`, for each of the four adjacent pairs absent from the footprint, the heading and the rotor read are those of
`corner_forced_table` at the colour `oddColour c`. `Arrival` is derived from the actual walk (`arrival_W`). -/
theorem corner_visit_forced_table : ∀ (σ₀ : SymbolField) (a b : Nat), (W σ₀ a).cell = (W σ₀ b).cell → (W σ₀ a).heading = (W σ₀ b).heading →
    ∀ (c : Cell) (n : Nat), a ≤ n → n < b → (W σ₀ n).cell = c →
    (neighbour c Side.north ∉ walkFootprint σ₀ a b → neighbour c Side.east ∉ walkFootprint σ₀ a b →
      (W σ₀ n).heading = (if oddColour c then Side.east else Side.north) ∧
      rotorOf ((W σ₀ n).symbols c) = (if oddColour c then Rotor.right else Rotor.left)) ∧
    (neighbour c Side.east ∉ walkFootprint σ₀ a b → neighbour c Side.south ∉ walkFootprint σ₀ a b →
      (W σ₀ n).heading = (if oddColour c then Side.east else Side.south) ∧
      rotorOf ((W σ₀ n).symbols c) = (if oddColour c then Rotor.left else Rotor.right)) ∧
    (neighbour c Side.south ∉ walkFootprint σ₀ a b → neighbour c Side.west ∉ walkFootprint σ₀ a b →
      (W σ₀ n).heading = (if oddColour c then Side.west else Side.south) ∧
      rotorOf ((W σ₀ n).symbols c) = (if oddColour c then Rotor.right else Rotor.left)) ∧
    (neighbour c Side.west ∉ walkFootprint σ₀ a b → neighbour c Side.north ∉ walkFootprint σ₀ a b →
      (W σ₀ n).heading = (if oddColour c then Side.west else Side.north) ∧
      rotorOf ((W σ₀ n).symbols c) = (if oddColour c then Rotor.left else Rotor.right)) := by
  intro σ₀ a b hcell hhead c n han hnb hn
  have harr : entryB (oddColour (W σ₀ n).cell) (W σ₀ n).heading.opposite = true := arrival_W σ₀ n
  rw [hn] at harr
  have T := corner_forced_table (oddColour c) (W σ₀ n).heading (rotorOf ((W σ₀ n).symbols c)) harr
  have A : ∀ u : Side, neighbour c u ∉ walkFootprint σ₀ a b →
      (W σ₀ n).heading.opposite ≠ u ∧ turn (rotorOf ((W σ₀ n).symbols c)) (W σ₀ n).heading ≠ u :=
    fun u hu => visit_avoids_absent_side σ₀ a b hcell hhead c u hu n han hnb hn
  refine ⟨fun hN hE => ?_, fun hE hS => ?_, fun hS hW => ?_, fun hW hN => ?_⟩
  · exact T.1 (A Side.north hN).1 (A Side.east hE).1 (A Side.north hN).2 (A Side.east hE).2
  · exact T.2.1 (A Side.east hE).1 (A Side.south hS).1 (A Side.east hE).2 (A Side.south hS).2
  · exact T.2.2.1 (A Side.south hS).1 (A Side.west hW).1 (A Side.south hS).2 (A Side.west hW).2
  · exact T.2.2.2 (A Side.west hW).1 (A Side.north hN).1 (A Side.west hW).2 (A Side.north hN).2

/-- **All rotor reads at the prescribed corner agree**: for a general adjacent pair `s`, `t` of neighbours absent
from the footprint, two visits `n, m ∈ [a, b)` to `c` have the same heading and read the same rotor. -/
theorem corner_visit_reads_agree : ∀ (σ₀ : SymbolField) (a b : Nat), (W σ₀ a).cell = (W σ₀ b).cell → (W σ₀ a).heading = (W σ₀ b).heading →
    ∀ (c : Cell) (s t : Side), s ≠ t → s ≠ t.opposite →
    neighbour c s ∉ walkFootprint σ₀ a b → neighbour c t ∉ walkFootprint σ₀ a b →
    ∀ (n m : Nat), a ≤ n → n < b → (W σ₀ n).cell = c → a ≤ m → m < b → (W σ₀ m).cell = c →
      (W σ₀ n).heading = (W σ₀ m).heading ∧
      rotorOf ((W σ₀ n).symbols c) = rotorOf ((W σ₀ m).symbols c) := by
  intro σ₀ a b hcell hhead c s t hst hso hs ht n m han hnb hn ham hmb hm
  have harn : entryB (oddColour (W σ₀ n).cell) (W σ₀ n).heading.opposite = true := arrival_W σ₀ n
  rw [hn] at harn
  have harm : entryB (oddColour (W σ₀ m).cell) (W σ₀ m).heading.opposite = true := arrival_W σ₀ m
  rw [hm] at harm
  have Sn := visit_avoids_absent_side σ₀ a b hcell hhead c s hs n han hnb hn
  have Tn := visit_avoids_absent_side σ₀ a b hcell hhead c t ht n han hnb hn
  have Sm := visit_avoids_absent_side σ₀ a b hcell hhead c s hs m ham hmb hm
  have Tm := visit_avoids_absent_side σ₀ a b hcell hhead c t ht m ham hmb hm
  exact corner_forced_unique s t (oddColour c) (W σ₀ n).heading (W σ₀ m).heading
    (rotorOf ((W σ₀ n).symbols c)) (rotorOf ((W σ₀ m).symbols c)) hst hso
    harn Sn.1 Tn.1 Sn.2 Tn.2 harm Sm.1 Tm.1 Sm.2 Tm.2

/-- **The departure count of a visited prescribed corner is one or two**: three departures would read the symbols
`s`, `s + 1`, `s + 2` (`W_symbols_interval`, `exists_departure_with_count`), which never share a rotor
(`no_three_same_rotor`), against `corner_visit_reads_agree`. The closing arrival is not a departure. -/
theorem corner_visit_count : ∀ (σ₀ : SymbolField) (a b : Nat), (W σ₀ a).cell = (W σ₀ b).cell → (W σ₀ a).heading = (W σ₀ b).heading →
    ∀ (c : Cell) (s t : Side), s ≠ t → s ≠ t.opposite → c ∈ walkFootprint σ₀ a b →
    neighbour c s ∉ walkFootprint σ₀ a b → neighbour c t ∉ walkFootprint σ₀ a b →
      departureCount σ₀ a (b - a) c = 1 ∨ departureCount σ₀ a (b - a) c = 2 := by
  intro σ₀ a b hcell hhead c s t hst hso hcmem hs ht
  have hpos : 0 < departureCount σ₀ a (b - a) c := by
    obtain ⟨k, hk, he⟩ := (mem_walkFootprint σ₀ a b c).mp hcmem
    exact departureCount_pos σ₀ a (b - a) c k hk he
  rcases Nat.lt_or_ge 2 (departureCount σ₀ a (b - a) c) with h3 | h3
  · exfalso
    obtain ⟨k0, hk0, hc0, hd0⟩ := exists_departure_with_count σ₀ a c (b - a) 0 (by omega)
    obtain ⟨k1, hk1, hc1, hd1⟩ := exists_departure_with_count σ₀ a c (b - a) 1 (by omega)
    obtain ⟨k2, hk2, hc2, hd2⟩ := exists_departure_with_count σ₀ a c (b - a) 2 h3
    have r01 := (corner_visit_reads_agree σ₀ a b hcell hhead c s t hst hso hs ht (a + k0) (a + k1)
      (by omega) (by omega) hc0 (by omega) (by omega) hc1).2
    have r02 := (corner_visit_reads_agree σ₀ a b hcell hhead c s t hst hso hs ht (a + k0) (a + k2)
      (by omega) (by omega) hc0 (by omega) (by omega) hc2).2
    have v0 := W_symbols_interval σ₀ a k0 c
    have v1 := W_symbols_interval σ₀ a k1 c
    have v2 := W_symbols_interval σ₀ a k2 c
    change (W σ₀ (a + k0)).symbols c = (W σ₀ a).symbols c + increment (departureCount σ₀ a k0 c) at v0
    change (W σ₀ (a + k1)).symbols c = (W σ₀ a).symbols c + increment (departureCount σ₀ a k1 c) at v1
    change (W σ₀ (a + k2)).symbols c = (W σ₀ a).symbols c + increment (departureCount σ₀ a k2 c) at v2
    rw [v0, v1, hd0, hd1] at r01
    rw [v0, v2, hd0, hd2] at r02
    exact no_three_same_rotor ((W σ₀ a).symbols c) (rotorOf ((W σ₀ a).symbols c + increment 0))
      ⟨rfl, r01.symm, r02.symm⟩
  · omega

/-- **The commission's sentence as one statement**: for a prescribed footprint cell with two adjacent neighbours
absent, all its rotor reads in the interval are equal and its departure count is one or two. -/
theorem corner_cell_visits : ∀ (σ₀ : SymbolField) (a b : Nat), (W σ₀ a).cell = (W σ₀ b).cell → (W σ₀ a).heading = (W σ₀ b).heading →
    ∀ (c : Cell) (s t : Side), s ≠ t → s ≠ t.opposite → c ∈ walkFootprint σ₀ a b →
    neighbour c s ∉ walkFootprint σ₀ a b → neighbour c t ∉ walkFootprint σ₀ a b →
      (∀ (n m : Nat), a ≤ n → n < b → (W σ₀ n).cell = c → a ≤ m → m < b → (W σ₀ m).cell = c →
        rotorOf ((W σ₀ n).symbols c) = rotorOf ((W σ₀ m).symbols c)) ∧
      (departureCount σ₀ a (b - a) c = 1 ∨ departureCount σ₀ a (b - a) c = 2) := by
  intro σ₀ a b hcell hhead c s t hst hso hcmem hs ht
  exact ⟨fun n m han hnb hn ham hmb hm =>
      (corner_visit_reads_agree σ₀ a b hcell hhead c s t hst hso hs ht n m han hnb hn ham hmb hm).2,
    corner_visit_count σ₀ a b hcell hhead c s t hst hso hcmem hs ht⟩

/-- **The count identity**: the departures at the times `a, …, a + m + n − 1` are those at `a, …, a + m − 1`
plus those at `a + m, …, a + m + n − 1` — an exact identity of natural numbers, by induction on `n` from the
definition of `departureCount`. -/
theorem departureCount_add : ∀ (σ₀ : SymbolField) (a m n : Nat) (c : Cell),
    departureCount σ₀ a (m + n) c = departureCount σ₀ a m c + departureCount σ₀ (a + m) n c := by
  intro σ₀ a m n c
  induction n with
  | zero => rfl
  | succ n ih =>
    show departureCount σ₀ a (m + n + 1) c = departureCount σ₀ a m c + departureCount σ₀ (a + m) (n + 1) c
    have e : a + m + n = a + (m + n) := Nat.add_assoc a m n
    by_cases h : (W σ₀ (a + (m + n))).cell = c
    · have h' : (W σ₀ (a + m + n)).cell = c := by rw [e]; exact h
      rw [departureCount_succ_of_eq σ₀ a (m + n) c h, departureCount_succ_of_eq σ₀ (a + m) n c h']
      omega
    · have h' : (W σ₀ (a + m + n)).cell ≠ c := by rw [e]; exact h
      rw [departureCount_succ_of_ne σ₀ a (m + n) c h, departureCount_succ_of_ne σ₀ (a + m) n c h']
      exact ih

end TurmiteLean.Parity
