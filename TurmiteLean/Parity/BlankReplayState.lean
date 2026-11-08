import TurmiteLean.Parity.BoundedReturns

/-!
# Finite-state blank replay, item 1: the finite replay state

Item 1 of the m6-blank-replay commission. Over a finite cell list `D` (duplicates are removed by `dedupCells`
before a replay is built, see `BlankReplayCoverage.lean`), the replay state holds only finite-indexed data: one ROW
per member of `D` — the member subtype `{x : Cell // x ∈ D}`, enumerated by the explicit list `D.attach` of length
|D| (`blankReplayRows_enumeration`) — carrying the row's symbol, its visited flag and the counter parities of its
four half-edges ⟨x, north⟩, ⟨x, east⟩, ⟨x, south⟩, ⟨x, west⟩, together with the head cell and the heading. No field
is a function on `Cell`, `LatticeHalfEdge` or `Nat`: the state retains no symbol field, no visitedness function and
no counter function. Every physical edge incident to `D` has at least one representative row entry; an edge with
both endpoint cells in `D` has two.

* `dedupCells` removes duplicates, keeping the last occurrence (the construction of the reviewed
  `exists_nodup_presentation`): `mem_dedupCells`, `dedupCells_nodup`, `dedupCells_length_le`, and the identity on a
  duplicate-free list (`dedupCells_eq_self_of_nodup`).
* `blankReplayMemDec` decides membership in a finite cell list by structural recursion on the list; it is the
  decision used by every table lookup of these modules (a local instance in each of them).
* `blankReplayInit`: the blank start `blank`, the head at the origin heading north, nothing visited, every parity
  false. The initial axis edge ⟨(0, 0), south⟩ decodes to parity false (`blankReplayInit_axis`): it is not a
  crossing.
* `BlankReplayState.exitSide` and `blankReplayStep` take a proof that the head lies in `D`: the step is defined only
  there. They use the public turning rule `turn (rotorOf …)` and the public symbol update `+ 1` on `Fin 4` as
  constants (the audit's reading M2). The departure row becomes visited, the arrival row is not marked. The crossed
  physical edge has the representative ⟨cell, s⟩ at the departure row, always in the table, and
  ⟨neighbour cell s, s.opposite⟩ at the arrival row, in the table exactly when the arrival cell lies in `D`; each
  entry is toggled at most once, and the two are different entries (`blankReplayStep_representatives_distinct`,
  from `neighbour_ne`), so one physical crossing is never toggled twice. Decoded: the crossed edge flips at both
  representatives (`blankReplayStep_parity_departure`, `blankReplayStep_parity_arrival`) and every other half-edge
  keeps its parity (`blankReplayStep_parity_other`).
* `BlankReplayState.Consistent`: both representatives of a physical edge with both endpoints in `D` carry the same
  parity; it holds initially and is preserved (`blankReplayStep_consistent`). The decoder `blankReplayParity` reads
  the representative of either endpoint and is well defined (`blankReplayParity_cross`); it decodes false on an
  edge with neither endpoint in `D`.
* `blankReplaySymbols`, `blankReplayVisited`: reconstruction decoders, used in statements and proofs and not part of
  the operational state, with the blank and false defaults outside `D`.

Nothing here refers to the genuine walker, to a return index or to a record; nothing is evaluated.
-/

namespace TurmiteLean.Parity

/-- **Membership in a finite cell list**, decided by structural recursion on the list. -/
@[instance_reducible] def blankReplayMemDec (x : Cell) : (D : List Cell) → Decidable (x ∈ D)
  | [] => isFalse (fun h => nomatch h)
  | y :: ys =>
    if hxy : x = y then isTrue (by subst hxy; exact List.Mem.head ys)
    else
      match blankReplayMemDec x ys with
      | isTrue h => isTrue (List.Mem.tail y h)
      | isFalse h => isFalse (fun hm => by
          cases hm with
          | head => exact hxy rfl
          | tail _ hm' => exact h hm')

attribute [local instance high] blankReplayMemDec

/-! ## Duplicate removal -/

/-- **Duplicate removal**, keeping the last occurrence of each cell. -/
def dedupCells : List Cell → List Cell
  | [] => []
  | x :: xs => if x ∈ xs then dedupCells xs else x :: dedupCells xs

theorem dedupCells_nil : dedupCells [] = [] := rfl

theorem dedupCells_cons (x : Cell) (xs : List Cell) :
    dedupCells (x :: xs) = if x ∈ xs then dedupCells xs else x :: dedupCells xs := rfl

/-- Duplicate removal keeps exactly the members. -/
theorem mem_dedupCells (L : List Cell) (x : Cell) : x ∈ dedupCells L ↔ x ∈ L := by
  induction L with
  | nil => exact Iff.rfl
  | cons a L ih =>
    by_cases ha : a ∈ L
    · rw [dedupCells_cons, ite_eq_left ha, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hx)
        · exact ha
        · exact hx
    · rw [dedupCells_cons, ite_eq_right ha, List.mem_cons, List.mem_cons, ih]

/-- Duplicate removal gives a duplicate-free list. -/
theorem dedupCells_nodup (L : List Cell) : (dedupCells L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a L ih =>
    by_cases ha : a ∈ L
    · rw [dedupCells_cons, ite_eq_left ha]
      exact ih
    · rw [dedupCells_cons, ite_eq_right ha]
      exact List.nodup_cons.mpr ⟨fun h => ha ((mem_dedupCells L a).mp h), ih⟩

/-- Duplicate removal does not lengthen a list. -/
theorem dedupCells_length_le (L : List Cell) : (dedupCells L).length ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a L ih =>
    by_cases ha : a ∈ L
    · rw [dedupCells_cons, ite_eq_left ha, List.length_cons]
      omega
    · rw [dedupCells_cons, ite_eq_right ha, List.length_cons, List.length_cons]
      omega

/-- On a duplicate-free list duplicate removal is the identity. -/
theorem dedupCells_eq_self_of_nodup (L : List Cell) (hL : L.Nodup) : dedupCells L = L := by
  induction L with
  | nil => exact dedupCells_nil
  | cons a L ih =>
    have h := List.nodup_cons.mp hL
    rw [dedupCells_cons, ite_eq_right h.1, ih h.2]

/-- On a duplicate-free list duplicate removal keeps the length. -/
theorem dedupCells_length_eq_of_nodup (L : List Cell) (hL : L.Nodup) : (dedupCells L).length = L.length := by
  rw [dedupCells_eq_self_of_nodup L hL]

/-! ## The finite state -/

/-- **The finite replay state over `D`**: one row per member of `D` — its symbol, its visited flag and the counter
parities of its four half-edges — and the head cell and heading. No field is a function on `Cell`,
`LatticeHalfEdge` or `Nat`. -/
structure BlankReplayState (D : List Cell) where
  /-- The symbol of each row. -/
  symbols : {x : Cell // x ∈ D} → Symbol
  /-- The visited flag of each row. -/
  visited : {x : Cell // x ∈ D} → Bool
  /-- The counter parity of the half-edge ⟨x, d⟩, for each row x and side d. -/
  parities : {x : Cell // x ∈ D} → Side → Bool
  /-- The head cell. -/
  cell : Cell
  /-- The heading. -/
  heading : Side

/-- **The rows are finite.** The row type of every table is enumerated by an explicit list of length |D|. -/
theorem blankReplayRows_enumeration (D : List Cell) :
    ∃ rows : List {x : Cell // x ∈ D}, rows.length = D.length ∧ ∀ y : {x : Cell // x ∈ D}, y ∈ rows :=
  ⟨D.attach, List.length_attach, List.mem_attach D⟩

/-- **The initial state**: the blank start, the head at the origin heading north, nothing visited, every counter
parity zero. -/
def blankReplayInit (D : List Cell) : BlankReplayState D where
  symbols := fun y => blank y.val
  visited := fun _ => false
  parities := fun _ _ => false
  cell := (0, 0)
  heading := .north

/-- The exit side, read only with the head in `D`: the public turning rule applied to the head row's symbol. -/
def BlankReplayState.exitSide {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D) : Side :=
  turn (rotorOf (st.symbols ⟨st.cell, h⟩)) st.heading

/-- **The finite step, defined only with the head in `D`.** The head row's symbol is incremented by the public
update `+ 1`; the departure row becomes visited and no other row changes its flag; the two representatives of the
crossed physical edge — the departure row's entry ⟨cell, s⟩ and, when the arrival cell lies in `D`, the arrival
row's entry ⟨neighbour cell s, s.opposite⟩ — are toggled, each once; the head moves to the neighbour through the
exit side `s`. -/
def blankReplayStep {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D) : BlankReplayState D where
  symbols := fun y => if y.val = st.cell then st.symbols y + 1 else st.symbols y
  visited := fun y => st.visited y || decide (y.val = st.cell)
  parities := fun y d =>
    if (y.val = st.cell ∧ d = st.exitSide h) ∨
        (y.val = neighbour st.cell (st.exitSide h) ∧ d = (st.exitSide h).opposite) then
      !(st.parities y d)
    else st.parities y d
  cell := neighbour st.cell (st.exitSide h)
  heading := st.exitSide h

theorem blankReplayStep_cell {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D) :
    (blankReplayStep st h).cell = neighbour st.cell (st.exitSide h) := rfl

theorem blankReplayStep_heading {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D) :
    (blankReplayStep st h).heading = st.exitSide h := rfl

theorem blankReplayStep_symbols {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D)
    (y : {x : Cell // x ∈ D}) :
    (blankReplayStep st h).symbols y = if y.val = st.cell then st.symbols y + 1 else st.symbols y := rfl

/-- The head row's symbol is incremented. -/
theorem blankReplayStep_symbols_departure {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D) :
    (blankReplayStep st h).symbols ⟨st.cell, h⟩ = st.symbols ⟨st.cell, h⟩ + 1 :=
  (blankReplayStep_symbols st h ⟨st.cell, h⟩).trans (ite_eq_left rfl)

/-- Every other row keeps its symbol. -/
theorem blankReplayStep_symbols_other {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D)
    (y : {x : Cell // x ∈ D}) (hy : y.val ≠ st.cell) : (blankReplayStep st h).symbols y = st.symbols y :=
  (blankReplayStep_symbols st h y).trans (ite_eq_right hy)

theorem blankReplayStep_visited {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D)
    (y : {x : Cell // x ∈ D}) : (blankReplayStep st h).visited y = (st.visited y || decide (y.val = st.cell)) :=
  rfl

/-- The departure row becomes visited. -/
theorem blankReplayStep_visited_departure {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D) :
    (blankReplayStep st h).visited ⟨st.cell, h⟩ = true := by
  show (st.visited ⟨st.cell, h⟩ || decide (st.cell = st.cell)) = true
  rw [decide_eq_true (rfl : st.cell = st.cell), Bool.or_true]

/-- Every other row, the arrival row included, keeps its flag: arriving does not mark. -/
theorem blankReplayStep_visited_other {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D)
    (y : {x : Cell // x ∈ D}) (hy : y.val ≠ st.cell) : (blankReplayStep st h).visited y = st.visited y := by
  rw [blankReplayStep_visited, decide_eq_false hy, Bool.or_false]

theorem blankReplayStep_parities {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D)
    (y : {x : Cell // x ∈ D}) (d : Side) :
    (blankReplayStep st h).parities y d =
      if (y.val = st.cell ∧ d = st.exitSide h) ∨
          (y.val = neighbour st.cell (st.exitSide h) ∧ d = (st.exitSide h).opposite) then
        !(st.parities y d)
      else st.parities y d := rfl

/-- The departure representative of the crossed edge is toggled. -/
theorem blankReplayStep_parities_departure {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D) :
    (blankReplayStep st h).parities ⟨st.cell, h⟩ (st.exitSide h) = !(st.parities ⟨st.cell, h⟩ (st.exitSide h)) :=
  (blankReplayStep_parities st h ⟨st.cell, h⟩ (st.exitSide h)).trans (ite_eq_left (Or.inl ⟨rfl, rfl⟩))

/-- The arrival representative of the crossed edge, when the arrival cell lies in `D`, is toggled. -/
theorem blankReplayStep_parities_arrival {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D)
    (hn : neighbour st.cell (st.exitSide h) ∈ D) :
    (blankReplayStep st h).parities ⟨neighbour st.cell (st.exitSide h), hn⟩ (st.exitSide h).opposite =
      !(st.parities ⟨neighbour st.cell (st.exitSide h), hn⟩ (st.exitSide h).opposite) :=
  (blankReplayStep_parities st h ⟨neighbour st.cell (st.exitSide h), hn⟩ (st.exitSide h).opposite).trans
    (ite_eq_left (Or.inr ⟨rfl, rfl⟩))

/-- Every entry that is neither representative of the crossed edge is unchanged. -/
theorem blankReplayStep_parities_other {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D)
    (y : {x : Cell // x ∈ D}) (d : Side)
    (hne : ¬ ((y.val = st.cell ∧ d = st.exitSide h) ∨
      (y.val = neighbour st.cell (st.exitSide h) ∧ d = (st.exitSide h).opposite))) :
    (blankReplayStep st h).parities y d = st.parities y d :=
  (blankReplayStep_parities st h y d).trans (ite_eq_right hne)

/-- **No double toggle.** The two representatives of the crossed physical edge are different table entries: no entry
satisfies both toggle conditions, because the arrival cell differs from the departure cell. -/
theorem blankReplayStep_representatives_distinct {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D)
    (y : {x : Cell // x ∈ D}) (d : Side) :
    ¬ ((y.val = st.cell ∧ d = st.exitSide h) ∧
      (y.val = neighbour st.cell (st.exitSide h) ∧ d = (st.exitSide h).opposite)) :=
  fun hb => neighbour_ne st.cell (st.exitSide h) (hb.2.1.symm.trans hb.1.1)

/-- The neighbour through the opposite side returns to the cell. -/
theorem blankReplay_neighbour_opposite (c : Cell) (s : Side) : neighbour (neighbour c s) s.opposite = c :=
  congrArg HalfEdge.cell (cross_involutive (⟨c, s⟩ : LatticeHalfEdge))

/-! ## Consistency and the parity decoder -/

/-- **The consistency invariant**: the two representatives ⟨y, d⟩ and ⟨neighbour y d, d.opposite⟩ of a physical
edge with both endpoint cells in `D` carry the same parity. -/
def BlankReplayState.Consistent {D : List Cell} (st : BlankReplayState D) : Prop :=
  ∀ (y : {x : Cell // x ∈ D}) (d : Side) (hz : neighbour y.val d ∈ D),
    st.parities ⟨neighbour y.val d, hz⟩ d.opposite = st.parities y d

/-- The initial state is consistent. -/
theorem blankReplayInit_consistent (D : List Cell) : (blankReplayInit D).Consistent := fun _ _ _ => rfl

/-- **The step preserves consistency.** The crossed edge toggles both of its representatives present in the table;
every other edge is untouched. -/
theorem blankReplayStep_consistent {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D)
    (hc : st.Consistent) : (blankReplayStep st h).Consistent := by
  intro y d hz
  have hy : neighbour (neighbour y.val d) d.opposite = y.val := blankReplay_neighbour_opposite y.val d
  have hiff : ((neighbour y.val d = st.cell ∧ d.opposite = st.exitSide h) ∨
      (neighbour y.val d = neighbour st.cell (st.exitSide h) ∧ d.opposite = (st.exitSide h).opposite)) ↔
      ((y.val = st.cell ∧ d = st.exitSide h) ∨
        (y.val = neighbour st.cell (st.exitSide h) ∧ d = (st.exitSide h).opposite)) := by
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine Or.inr ⟨?_, ?_⟩
        · rw [← hy, h1, h2]
        · rw [← h2, Side.opposite_involutive]
      · have hd : d = st.exitSide h := by
          have h3 := congrArg Side.opposite h2
          rw [Side.opposite_involutive, Side.opposite_involutive] at h3
          exact h3
        refine Or.inl ⟨?_, hd⟩
        rw [← hy, h1, h2, blankReplay_neighbour_opposite]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr ⟨by rw [h1, h2], by rw [h2]⟩
      · refine Or.inl ⟨?_, ?_⟩
        · rw [h1, h2, blankReplay_neighbour_opposite]
        · rw [h2, Side.opposite_involutive]
  show (if (neighbour y.val d = st.cell ∧ d.opposite = st.exitSide h) ∨
        (neighbour y.val d = neighbour st.cell (st.exitSide h) ∧ d.opposite = (st.exitSide h).opposite) then
      !(st.parities ⟨neighbour y.val d, hz⟩ d.opposite)
    else st.parities ⟨neighbour y.val d, hz⟩ d.opposite) =
    (if (y.val = st.cell ∧ d = st.exitSide h) ∨
        (y.val = neighbour st.cell (st.exitSide h) ∧ d = (st.exitSide h).opposite) then
      !(st.parities y d)
    else st.parities y d)
  by_cases hcond : (y.val = st.cell ∧ d = st.exitSide h) ∨
      (y.val = neighbour st.cell (st.exitSide h) ∧ d = (st.exitSide h).opposite)
  · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, hc y d hz]
  · rw [ite_eq_right (fun h' => hcond (hiff.mp h')), ite_eq_right hcond, hc y d hz]

/-- Equal rows and sides read equal parities. -/
theorem blankReplay_parities_congr {D : List Cell} (st : BlankReplayState D) {y y' : {x : Cell // x ∈ D}}
    {d d' : Side} (hy : y.val = y'.val) (hd : d = d') : st.parities y d = st.parities y' d' := by
  rw [Subtype.ext hy, hd]

/-- **The parity decoder**: the parity of a half-edge read from the row of its own cell, or else from the row of
the other endpoint (the representative `cross p`), or false when neither endpoint lies in `D`. -/
def blankReplayParity {D : List Cell} (st : BlankReplayState D) (p : LatticeHalfEdge) : Bool :=
  if h : p.cell ∈ D then st.parities ⟨p.cell, h⟩ p.side
  else if h' : (cross p).cell ∈ D then st.parities ⟨(cross p).cell, h'⟩ (cross p).side
  else false

theorem blankReplayParity_of_mem {D : List Cell} (st : BlankReplayState D) (p : LatticeHalfEdge)
    (h : p.cell ∈ D) : blankReplayParity st p = st.parities ⟨p.cell, h⟩ p.side :=
  dite_eq_left h

theorem blankReplayParity_of_cross_mem {D : List Cell} (st : BlankReplayState D) (p : LatticeHalfEdge)
    (h : p.cell ∉ D) (h' : (cross p).cell ∈ D) :
    blankReplayParity st p = st.parities ⟨(cross p).cell, h'⟩ (cross p).side := by
  show (if h : p.cell ∈ D then st.parities ⟨p.cell, h⟩ p.side
    else if h' : (cross p).cell ∈ D then st.parities ⟨(cross p).cell, h'⟩ (cross p).side else false) = _
  rw [dite_eq_right h, dite_eq_left h']

theorem blankReplayParity_of_not_mem {D : List Cell} (st : BlankReplayState D) (p : LatticeHalfEdge)
    (h : p.cell ∉ D) (h' : (cross p).cell ∉ D) : blankReplayParity st p = false := by
  show (if h : p.cell ∈ D then st.parities ⟨p.cell, h⟩ p.side
    else if h' : (cross p).cell ∈ D then st.parities ⟨(cross p).cell, h'⟩ (cross p).side else false) = _
  rw [dite_eq_right h, dite_eq_right h']

/-- **The decoder is well defined for either representative**: on a consistent state the two representatives
`p` and `cross p` of a physical edge decode to the same parity. -/
theorem blankReplayParity_cross {D : List Cell} (st : BlankReplayState D) (hc : st.Consistent)
    (p : LatticeHalfEdge) : blankReplayParity st (cross p) = blankReplayParity st p := by
  have hcc : cross (cross p) = p := cross_involutive p
  by_cases h1 : p.cell ∈ D
  · by_cases h2 : (cross p).cell ∈ D
    · rw [blankReplayParity_of_mem st (cross p) h2, blankReplayParity_of_mem st p h1]
      exact hc ⟨p.cell, h1⟩ p.side h2
    · have h3 : (cross (cross p)).cell ∈ D := by rw [hcc]; exact h1
      rw [blankReplayParity_of_cross_mem st (cross p) h2 h3, blankReplayParity_of_mem st p h1]
      exact blankReplay_parities_congr st (congrArg HalfEdge.cell hcc) (congrArg HalfEdge.side hcc)
  · by_cases h2 : (cross p).cell ∈ D
    · rw [blankReplayParity_of_mem st (cross p) h2, blankReplayParity_of_cross_mem st p h1 h2]
    · have h3 : ¬ (cross (cross p)).cell ∈ D := by rw [hcc]; exact h1
      rw [blankReplayParity_of_not_mem st (cross p) h2 h3, blankReplayParity_of_not_mem st p h1 h2]

/-- Every half-edge decodes to parity false in the initial state. -/
theorem blankReplayInit_parity (D : List Cell) (p : LatticeHalfEdge) :
    blankReplayParity (blankReplayInit D) p = false := by
  by_cases h1 : p.cell ∈ D
  · exact (blankReplayParity_of_mem _ p h1).trans rfl
  · by_cases h2 : (cross p).cell ∈ D
    · exact (blankReplayParity_of_cross_mem _ p h1 h2).trans rfl
    · exact blankReplayParity_of_not_mem _ p h1 h2

/-- **The initial axis edge is not a crossing**: it decodes to parity false. -/
theorem blankReplayInit_axis (D : List Cell) : blankReplayParity (blankReplayInit D) axisEdge = false :=
  blankReplayInit_parity D axisEdge

/-- **One crossing, one toggle (decoded), departure side.** -/
theorem blankReplayStep_parity_departure {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D) :
    blankReplayParity (blankReplayStep st h) ⟨st.cell, st.exitSide h⟩ =
      !(blankReplayParity st ⟨st.cell, st.exitSide h⟩) := by
  rw [blankReplayParity_of_mem (blankReplayStep st h) ⟨st.cell, st.exitSide h⟩ h,
    blankReplayParity_of_mem st ⟨st.cell, st.exitSide h⟩ h]
  exact blankReplayStep_parities_departure st h

/-- **One crossing, one toggle (decoded), arrival side.** On a consistent state the other representative of the
crossed edge flips as well, whether or not the arrival cell lies in `D`. -/
theorem blankReplayStep_parity_arrival {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D)
    (hc : st.Consistent) :
    blankReplayParity (blankReplayStep st h) (cross ⟨st.cell, st.exitSide h⟩) =
      !(blankReplayParity st (cross ⟨st.cell, st.exitSide h⟩)) := by
  rw [blankReplayParity_cross _ (blankReplayStep_consistent st h hc), blankReplayParity_cross st hc]
  exact blankReplayStep_parity_departure st h

/-- **Nothing else changes (decoded).** A half-edge that is neither representative of the crossed edge keeps its
decoded parity. -/
theorem blankReplayStep_parity_other {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D)
    (p : LatticeHalfEdge) (hp1 : p ≠ ⟨st.cell, st.exitSide h⟩) (hp2 : p ≠ cross ⟨st.cell, st.exitSide h⟩) :
    blankReplayParity (blankReplayStep st h) p = blankReplayParity st p := by
  have key : ∀ (u : {x : Cell // x ∈ D}) (e : Side),
      (⟨u.val, e⟩ : LatticeHalfEdge) ≠ ⟨st.cell, st.exitSide h⟩ →
      (⟨u.val, e⟩ : LatticeHalfEdge) ≠ cross ⟨st.cell, st.exitSide h⟩ →
      (blankReplayStep st h).parities u e = st.parities u e := by
    intro u e hu1 hu2
    apply blankReplayStep_parities_other
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hu1 (by rw [h1, h2])
    · exact hu2 (by rw [h1, h2]; rfl)
  by_cases h1 : p.cell ∈ D
  · rw [blankReplayParity_of_mem _ p h1, blankReplayParity_of_mem st p h1]
    exact key ⟨p.cell, h1⟩ p.side hp1 hp2
  · by_cases h2 : (cross p).cell ∈ D
    · rw [blankReplayParity_of_cross_mem _ p h1 h2, blankReplayParity_of_cross_mem st p h1 h2]
      apply key ⟨(cross p).cell, h2⟩ (cross p).side
      · intro he
        have he' : cross p = ⟨st.cell, st.exitSide h⟩ := he
        exact hp2 (by rw [← he', cross_involutive])
      · intro he
        have he' : cross p = cross ⟨st.cell, st.exitSide h⟩ := he
        exact hp1 (cross_injective he')
    · rw [blankReplayParity_of_not_mem _ p h1 h2, blankReplayParity_of_not_mem st p h1 h2]

/-! ## Reconstruction decoders and the all-visited test -/

/-- The symbol field decoded from the table: the row's symbol on `D`, the blank start's symbol elsewhere. -/
def blankReplaySymbols {D : List Cell} (st : BlankReplayState D) : SymbolField := fun x =>
  if h : x ∈ D then st.symbols ⟨x, h⟩ else blank x

/-- The visited set decoded from the table: the row's flag on `D`, false elsewhere. -/
def blankReplayVisited {D : List Cell} (st : BlankReplayState D) : Cell → Bool := fun x =>
  if h : x ∈ D then st.visited ⟨x, h⟩ else false

theorem blankReplaySymbols_of_mem {D : List Cell} (st : BlankReplayState D) (x : Cell) (h : x ∈ D) :
    blankReplaySymbols st x = st.symbols ⟨x, h⟩ := dite_eq_left h

theorem blankReplaySymbols_of_not_mem {D : List Cell} (st : BlankReplayState D) (x : Cell) (h : x ∉ D) :
    blankReplaySymbols st x = blank x := dite_eq_right h

theorem blankReplayVisited_of_mem {D : List Cell} (st : BlankReplayState D) (x : Cell) (h : x ∈ D) :
    blankReplayVisited st x = st.visited ⟨x, h⟩ := dite_eq_left h

theorem blankReplayVisited_of_not_mem {D : List Cell} (st : BlankReplayState D) (x : Cell) (h : x ∉ D) :
    blankReplayVisited st x = false := dite_eq_right h

/-- Every row of the table is visited: a finite test over the enumeration `D.attach`. -/
def blankReplayAllVisited {D : List Cell} (st : BlankReplayState D) : Bool := D.attach.all (fun y => st.visited y)

theorem blankReplayAllVisited_iff {D : List Cell} (st : BlankReplayState D) :
    blankReplayAllVisited st = true ↔ ∀ y : {x : Cell // x ∈ D}, st.visited y = true := by
  show D.attach.all (fun y => st.visited y) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro hall y
    exact hall y (List.mem_attach D y)
  · intro hall y _
    exact hall y

end TurmiteLean.Parity
