import TurmiteLean.TilingConnectivity

/-!
# The four-arc reduction: grid corners, the corner potential of a `Fin 2` mark of the sides, and its transport along unmarked sides (new module)

New in the M2 milestone of 2026-12-16 on the four-arc reduction at gap three. It formalises Lemma V, paragraph [2.7]
of the paper audit `docs/m2_all_odd_support_curve_four_arc_audit.md`, and the transport of paragraph [2.10], which
until this module were paper reasoning and not kernel-checked. It imports `TurmiteLean.TilingConnectivity` only and
nothing of the return theory; it changes no existing module.

**Coordinates.** A cell x = (a, d) has its centre at the doubled point (2a, 2d), and `midpoint` gives the doubled
position of a side midpoint (`Lattice.lean`). A GRID CORNER is indexed by the cell of which it is the north-east
corner: the index w = (i, k) names the doubled point `cornerPoint w` = (2i + 1, 2k + 1). So the corners of the cell
(a, d) have the indices: north-east (a, d), north-west (a - 1, d), south-west (a - 1, d - 1), south-east (a, d - 1).
`cornerLow z` and `cornerHigh z` are the two ends of the side of the half-edge z: the western and the eastern end of a
north or south side, the southern and the northern end of an east or west side. The endpoint table
(`corner_ends_table`, V1), for the cell (a, d):

    side     cornerLow          cornerHigh
    north    (a - 1, d)         (a, d)
    east     (a, d - 1)         (a, d)
    south    (a - 1, d - 1)     (a, d - 1)
    west     (a - 1, d - 1)     (a - 1, d)

`corner_ends_physical` (V2) checks it against the physical positions (the two ends lie one doubled unit either side of
the midpoint: horizontally for north and south, vertically for east and west), and `corner_ends_cross` (V3) shows that
`cross` keeps both ends: ⟨x, s⟩ and `cross ⟨x, s⟩` name the same side. Cell centres, side midpoints and grid corners
stay distinct objects; a corner index is a `Cell` only as a pair of integers.

**What is proved.**
* `exists_two_sided_primitive` (V4): every g : Int → Fin 2 has a primitive F with F (i - 1) + F i = g i at every
  integer i, through zero and into the negatives.
* `exists_corner_potential` (A, Lemma V): every μ : LatticeHalfEdge → Fin 2 with μ (cross z) = μ z and sum 0 over the
  four sides of every cell has a potential f on the corner indices, f (cornerLow z) + f (cornerHigh z) = μ z at every
  half-edge z. No finite support, no path-independence hypothesis, no bound on the marked sides of a cell (all four
  sides of a cell may be marked); `Fin 2` addition throughout.
* `potential_constant_on_unmarked_path` (P1) and `potential_constant_on_unmarked_component` (P2): for any potential f
  of any μ and any tiling T, along a finite sequence of cross and tile-mate steps of T through half-edges with μ = 0
  (P1), or along the whole curve of a half-edge g in T when μ vanishes on that curve (P2), both ends of every side
  carry the bit of the first end. P1 needs no component and is stated for later use.

**How.** V4: two recursions on `Nat`, upwards from 0 and downwards from -1, glued into one function on the integers by
the recursor of the integers (`Int.rec`); `Int.eq_nat_or_neg` only splits the cases when the identity is checked; three
`Fin 2` tables. A: F is a primitive of a ↦ μ ⟨(a, 0), north⟩ and G a one of d ↦ μ ⟨(a, d), east⟩ (V4 and
`Classical.axiomOfChoice`), and f (a, d) = F a + G a 0 + G a d. The east identity holds by construction and the north
identity on the row d = 0 by F; `potential_of_east_and_row` carries the north identity up and down from that row by
the cell equation (the south side of a cell is the north side of the cell below, its west side the east side of the
cell to the west, through `cross` and the hypothesis on μ) and reaches the south and west sides through `cross`. P1,
P2: at a side with μ = 0 both ends carry one bit (`fin2_eq_of_add_eq_zero`); `cross` keeps both ends (V3); a
tile-mate step joins two different, non-opposite sides of one cell, which share a corner (`mate_common_corner`, a
table over tiles and sides); `step_keeps_bit` combines these, P1 by induction on the index, P2 by induction on the
constructors of `AlternatingGraph.Connected`. `pair_eq` and the `Fin 2` tables `fin2_*` are one-line helpers.

**Inherited, not reproved.** `Cell`, `LatticeHalfEdge`, `neighbour`, `cross` and `midpoint` (`Lattice`); `Tile` and
`Tile.mate` (`TruchetTiles`); `Configuration`, `Configuration.internal` and `Configuration.CurveConnected`
(`TilingConnectivity`) with the constructors `refl`, `segment` and `repairing` of `AlternatingGraph.Connected`; `Side`
(`Matching`); from Lean's core library `Classical.axiomOfChoice`, `Int.eq_nat_or_neg`, `Int.negSucc_eq`,
`Int.add_sub_cancel`, `Nat.le_of_succ_le`, `Nat.lt_of_succ_le` and `Nat.le_refl`, with the tactics `decide` for the
tables over `Fin 2`, tiles and sides and `omega` for integer arithmetic.

**General and conditional.** These statements concern arbitrary marks and tilings: no turmite, walk, lap or return
hypothesis. Their use for the support curves at gap three is in the sibling modules `FourArcLoop` and `GapThree`.
Nothing here asserts that a mark or a tiling with given properties exists. Still open, and outside this module:
question (E) of the audit, whether every support curve at gap three has an incident cell with even symbol.
-/

namespace TurmiteLean.Highways.PlateauFourArcReduction

/-- The physical position, in doubled integer coordinates (the coordinates of `midpoint`), of the grid corner with
index `w`: the index of a grid corner is the cell of which it is the north-east corner. -/
def cornerPoint (w : Cell) : Cell := (2 * w.1 + 1, 2 * w.2 + 1)

/-- The index of the western end (north and south sides) or the southern end (east and west sides) of the side of
`z`. -/
def cornerLow (z : LatticeHalfEdge) : Cell := match z.side with
  | .north => (z.cell.1 - 1, z.cell.2) | .east => (z.cell.1, z.cell.2 - 1)
  | .south => (z.cell.1 - 1, z.cell.2 - 1) | .west => (z.cell.1 - 1, z.cell.2 - 1)

/-- The index of the eastern end (north and south sides) or the northern end (east and west sides) of the side of
`z`. -/
def cornerHigh (z : LatticeHalfEdge) : Cell := match z.side with
  | .north => (z.cell.1, z.cell.2) | .east => (z.cell.1, z.cell.2)
  | .south => (z.cell.1, z.cell.2 - 1) | .west => (z.cell.1 - 1, z.cell.2)

/-- Two integer pairs with equal entries are equal. -/
private theorem pair_eq {a b c d : Int} (h₁ : a = c) (h₂ : b = d) : ((a, b) : Cell) = (c, d) := by
  rw [h₁, h₂]

/-- **The endpoint table.** For every cell x = (x.1, x.2): the north side runs from the corner (x.1 - 1, x.2) to
(x.1, x.2), the east side from (x.1, x.2 - 1) to (x.1, x.2), the south side from (x.1 - 1, x.2 - 1) to
(x.1, x.2 - 1) and the west side from (x.1 - 1, x.2 - 1) to (x.1 - 1, x.2), each corner named by the cell of which it
is the north-east corner. -/
theorem corner_ends_table (x : Cell) :
    (cornerLow ⟨x, .north⟩ = (x.1 - 1, x.2) ∧ cornerHigh ⟨x, .north⟩ = (x.1, x.2)) ∧
      (cornerLow ⟨x, .east⟩ = (x.1, x.2 - 1) ∧ cornerHigh ⟨x, .east⟩ = (x.1, x.2)) ∧
      (cornerLow ⟨x, .south⟩ = (x.1 - 1, x.2 - 1) ∧ cornerHigh ⟨x, .south⟩ = (x.1, x.2 - 1)) ∧
      (cornerLow ⟨x, .west⟩ = (x.1 - 1, x.2 - 1) ∧ cornerHigh ⟨x, .west⟩ = (x.1 - 1, x.2)) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **The two ends of a side, physically.** In doubled coordinates the two ends of a north or south side lie one unit
west and one unit east of its midpoint, and the two ends of an east or west side one unit south and one unit north of
its midpoint. -/
theorem corner_ends_physical (z : LatticeHalfEdge) :
    ((z.side = .north ∨ z.side = .south) →
        cornerPoint (cornerLow z) = ((midpoint z).1 - 1, (midpoint z).2) ∧
          cornerPoint (cornerHigh z) = ((midpoint z).1 + 1, (midpoint z).2)) ∧
      ((z.side = .east ∨ z.side = .west) →
        cornerPoint (cornerLow z) = ((midpoint z).1, (midpoint z).2 - 1) ∧
          cornerPoint (cornerHigh z) = ((midpoint z).1, (midpoint z).2 + 1)) := by
  obtain ⟨⟨a, d⟩, s⟩ := z
  cases s
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide : ¬ (Side.north = Side.east ∨ Side.north = Side.west))⟩
    show ((2 * (a - 1) + 1, 2 * d + 1) : Cell) = (2 * a - 1, 2 * d + 1) ∧
      ((2 * a + 1, 2 * d + 1) : Cell) = (2 * a + 1, 2 * d + 1)
    exact ⟨pair_eq (by omega) rfl, rfl⟩
  · refine ⟨fun h => absurd h (by decide : ¬ (Side.east = Side.north ∨ Side.east = Side.south)), fun _ => ?_⟩
    show ((2 * a + 1, 2 * (d - 1) + 1) : Cell) = (2 * a + 1, 2 * d - 1) ∧
      ((2 * a + 1, 2 * d + 1) : Cell) = (2 * a + 1, 2 * d + 1)
    exact ⟨pair_eq rfl (by omega), rfl⟩
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide : ¬ (Side.south = Side.east ∨ Side.south = Side.west))⟩
    show ((2 * (a - 1) + 1, 2 * (d - 1) + 1) : Cell) = (2 * a - 1, 2 * d - 1) ∧
      ((2 * a + 1, 2 * (d - 1) + 1) : Cell) = (2 * a + 1, 2 * d - 1)
    exact ⟨pair_eq (by omega) (by omega), pair_eq rfl (by omega)⟩
  · refine ⟨fun h => absurd h (by decide : ¬ (Side.west = Side.north ∨ Side.west = Side.south)), fun _ => ?_⟩
    show ((2 * (a - 1) + 1, 2 * (d - 1) + 1) : Cell) = (2 * a - 1, 2 * d - 1) ∧
      ((2 * (a - 1) + 1, 2 * d + 1) : Cell) = (2 * a - 1, 2 * d + 1)
    exact ⟨pair_eq (by omega) (by omega), pair_eq (by omega) rfl⟩

/-- **`cross` keeps the two ends of a side.** The half-edge `cross z` lies on the same side as `z`, so its two corner
ends are those of `z`, in the same order. -/
theorem corner_ends_cross (z : LatticeHalfEdge) :
    cornerLow (cross z) = cornerLow z ∧ cornerHigh (cross z) = cornerHigh z := by
  obtain ⟨⟨a, d⟩, s⟩ := z
  cases s
  · show ((a - 1, d + 1 - 1) : Cell) = (a - 1, d) ∧ ((a, d + 1 - 1) : Cell) = (a, d)
    exact ⟨pair_eq rfl (by omega), pair_eq rfl (by omega)⟩
  · show ((a + 1 - 1, d - 1) : Cell) = (a, d - 1) ∧ ((a + 1 - 1, d) : Cell) = (a, d)
    exact ⟨pair_eq (by omega) rfl, pair_eq (by omega) rfl⟩
  · show ((a - 1, d - 1) : Cell) = (a - 1, d - 1) ∧ ((a, d - 1) : Cell) = (a, d - 1)
    exact ⟨rfl, rfl⟩
  · show ((a - 1, d - 1) : Cell) = (a - 1, d - 1) ∧ ((a - 1, d) : Cell) = (a - 1, d)
    exact ⟨rfl, rfl⟩

/-- A `Fin 2` table: a + (a + b) = b. -/
private theorem fin2_cancel_left (a b : Fin 2) : a + (a + b) = b := by
  revert a b
  decide

/-- A `Fin 2` table: (0 + b) + 0 = b. -/
private theorem fin2_zero_sides (b : Fin 2) : (0 + b) + 0 = b := by
  revert b
  decide

/-- A `Fin 2` table: (a + b) + a = b. -/
private theorem fin2_cancel_right (a b : Fin 2) : (a + b) + a = b := by
  revert a b
  decide

/-- **A two-sided primitive on the integers.** Every function g from the integers to `Fin 2` is the sequence of
increments of some F: F (i - 1) + F i = g i at every integer i, through zero and at negative i. -/
theorem exists_two_sided_primitive (g : Int → Fin 2) :
    ∃ F : Int → Fin 2, ∀ i : Int, F (i - 1) + F i = g i := by
  obtain ⟨up, hu0, hus⟩ : ∃ up : Nat → Fin 2, up 0 = 0 ∧ ∀ n : Nat, up (n + 1) = up n + g ((n : Int) + 1) :=
    ⟨fun n => Nat.rec (motive := fun _ => Fin 2) 0 (fun k acc => acc + g ((k : Int) + 1)) n, rfl, fun _ => rfl⟩
  obtain ⟨down, hd0, hds⟩ : ∃ down : Nat → Fin 2, down 0 = 0 ∧ ∀ n : Nat, down (n + 1) = down n + g (-(n : Int)) :=
    ⟨fun n => Nat.rec (motive := fun _ => Fin 2) 0 (fun k acc => acc + g (-(k : Int))) n, rfl, fun _ => rfl⟩
  obtain ⟨F, hFp, hFn⟩ : ∃ F : Int → Fin 2, (∀ n : Nat, F (n : Int) = up n) ∧
      ∀ n : Nat, F (Int.negSucc n) = down (n + 1) :=
    ⟨fun i => Int.rec (motive := fun _ => Fin 2) (fun n => up n) (fun n => down (n + 1)) i, fun _ => rfl,
      fun _ => rfl⟩
  have hFm : ∀ m : Nat, F (-(m : Int) - 1) = down (m + 1) := by
    intro m
    have e : -(m : Int) - 1 = Int.negSucc m := by
      rw [Int.negSucc_eq]
      omega
    rw [e]
    exact hFn m
  have hzero : F (0 - 1) + F 0 = g 0 := by
    have e₁ : (0 : Int) - 1 = -((0 : Nat) : Int) - 1 := by omega
    have e₂ : -((0 : Nat) : Int) = 0 := by omega
    rw [e₁, hFm 0, hds 0, hd0, e₂]
    have e₃ : F 0 = up 0 := hFp 0
    rw [e₃, hu0]
    exact fin2_zero_sides (g 0)
  refine ⟨F, fun i => ?_⟩
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg i
  · by_cases h0 : n = 0
    · have e : i = 0 := by omega
      rw [e]
      exact hzero
    · obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨n - 1, by omega⟩
      have e₁ : i - 1 = (k : Int) := by omega
      have e₂ : i = ((k + 1 : Nat) : Int) := hn
      have e₃ : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [e₁, e₂, hFp k, hFp (k + 1), hus k, e₃]
      exact fin2_cancel_left (up k) (g ((k : Int) + 1))
  · by_cases h0 : n = 0
    · have e : i = 0 := by omega
      rw [e]
      exact hzero
    · obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨n - 1, by omega⟩
      have e₁ : i - 1 = -((k + 1 : Nat) : Int) - 1 := by omega
      have e₂ : i = -(k : Int) - 1 := by omega
      have e₃ : i = -((k + 1 : Nat) : Int) := hn
      rw [e₁, hFm (k + 1), hds (k + 1)]
      have e₄ : F i = down (k + 1) := by
        rw [e₂]
        exact hFm k
      rw [e₄, e₃]
      exact fin2_cancel_right (down (k + 1)) (g (-((k + 1 : Nat) : Int)))

/-- A `Fin 2` table: the east identity of the potential F a + G a 0 + G a d. -/
private theorem fin2_east (x y p q : Fin 2) : (x + y + p) + (x + y + q) = p + q := by
  revert x y p q
  decide

/-- A `Fin 2` table: the north identity of the potential on the row d = 0. -/
private theorem fin2_row (p y q z : Fin 2) : (p + y + y) + (q + z + z) = p + q := by
  revert p y q z
  decide

/-- A `Fin 2` table: the cell equation carries the north identity one row up. -/
private theorem fin2_up (n p q r s : Fin 2) (h : n + (p + q) + (r + p) + (r + s) = 0) : s + q = n := by
  revert n p q r s
  decide

/-- A `Fin 2` table: the cell equation carries the north identity one row down. -/
private theorem fin2_down (S p p' r r' : Fin 2) (h : (r + p) + (p' + p) + S + (r' + r) = 0) : r' + p' = S := by
  revert S p p' r r'
  decide

/-- From the east identity everywhere and the north identity on the row 0, the potential identity at every side. -/
private theorem potential_of_east_and_row (μ : LatticeHalfEdge → Fin 2)
    (hcross : ∀ z : LatticeHalfEdge, μ (cross z) = μ z)
    (hcell : ∀ x : Cell, μ ⟨x, .north⟩ + μ ⟨x, .east⟩ + μ ⟨x, .south⟩ + μ ⟨x, .west⟩ = 0) (f : Cell → Fin 2)
    (heast : ∀ a d : Int, f (a, d - 1) + f (a, d) = μ ⟨(a, d), .east⟩)
    (hrow : ∀ a : Int, f (a - 1, 0) + f (a, 0) = μ ⟨(a, 0), .north⟩) :
    ∀ z : LatticeHalfEdge, f (cornerLow z) + f (cornerHigh z) = μ z := by
  have hup : ∀ a d : Int, f (a - 1, d) + f (a, d) = μ ⟨(a, d), .north⟩ →
      f (a - 1, d + 1) + f (a, d + 1) = μ ⟨(a, d + 1), .north⟩ := by
    intro a d hd
    have hc := hcell (a, d + 1)
    have hE := heast a (d + 1)
    have hW := heast (a - 1) (d + 1)
    have hS : μ ⟨(a, d + 1), .south⟩ = μ ⟨(a, d), .north⟩ := by
      have h₁ : μ ⟨(a, d + 1), .south⟩ = μ ⟨(a, d + 1 - 1), .north⟩ := (hcross ⟨(a, d + 1), .south⟩).symm
      rw [h₁, Int.add_sub_cancel]
    have hWc : μ ⟨(a, d + 1), .west⟩ = μ ⟨(a - 1, d + 1), .east⟩ := (hcross ⟨(a, d + 1), .west⟩).symm
    rw [Int.add_sub_cancel] at hE hW
    rw [hS, hWc, ← hE, ← hW, ← hd] at hc
    exact fin2_up _ _ _ _ _ hc
  have hdown : ∀ a d : Int, f (a - 1, d) + f (a, d) = μ ⟨(a, d), .north⟩ →
      f (a - 1, d - 1) + f (a, d - 1) = μ ⟨(a, d - 1), .north⟩ := by
    intro a d hd
    have hc := hcell (a, d)
    have hS : μ ⟨(a, d), .south⟩ = μ ⟨(a, d - 1), .north⟩ := (hcross ⟨(a, d), .south⟩).symm
    have hWc : μ ⟨(a, d), .west⟩ = μ ⟨(a - 1, d), .east⟩ := (hcross ⟨(a, d), .west⟩).symm
    rw [hS, hWc, ← heast a d, ← heast (a - 1) d, ← hd] at hc
    exact fin2_down _ _ _ _ _ hc
  have hnorth : ∀ a d : Int, f (a - 1, d) + f (a, d) = μ ⟨(a, d), .north⟩ := by
    intro a d
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg d
    · subst hn
      induction n with
      | zero => exact hrow a
      | succ k ih =>
        have h := hup a (k : Int) ih
        have e : (k : Int) + 1 = ((k + 1 : Nat) : Int) := by omega
        rw [e] at h
        exact h
    · subst hn
      induction n with
      | zero => exact hrow a
      | succ k ih =>
        have h := hdown a (-(k : Int)) ih
        have e : -(k : Int) - 1 = -((k + 1 : Nat) : Int) := by omega
        rw [e] at h
        exact h
  intro z
  obtain ⟨⟨a, d⟩, s⟩ := z
  cases s
  · exact hnorth a d
  · exact heast a d
  · exact (hnorth a (d - 1)).trans (hcross ⟨(a, d), .south⟩)
  · exact (heast (a - 1) d).trans (hcross ⟨(a, d), .west⟩)

/-- **Lemma V: a corner potential.** Let μ give every lattice half-edge a value in `Fin 2`, the same value at `z` and at
`cross z` (one value per side), with sum 0 over the four sides of every cell. Then some function f on the corner
indices satisfies f (cornerLow z) + f (cornerHigh z) = μ z at every half-edge z: the value of every side is the sum
of the values of f at its two ends. Nothing restricts the support of μ or the number of marked sides of a cell. -/
theorem exists_corner_potential (μ : LatticeHalfEdge → Fin 2) (hcross : ∀ z : LatticeHalfEdge, μ (cross z) = μ z)
    (hcell : ∀ x : Cell, μ ⟨x, .north⟩ + μ ⟨x, .east⟩ + μ ⟨x, .south⟩ + μ ⟨x, .west⟩ = 0) :
    ∃ f : Cell → Fin 2, ∀ z : LatticeHalfEdge, f (cornerLow z) + f (cornerHigh z) = μ z := by
  obtain ⟨F, hF⟩ := exists_two_sided_primitive (fun a => μ ⟨(a, 0), .north⟩)
  obtain ⟨G, hG⟩ := Classical.axiomOfChoice
    (fun a : Int => exists_two_sided_primitive (fun d => μ ⟨(a, d), .east⟩))
  refine ⟨fun w => F w.1 + G w.1 0 + G w.1 w.2,
    potential_of_east_and_row μ hcross hcell (fun w => F w.1 + G w.1 0 + G w.1 w.2) (fun a d => ?_) (fun a => ?_)⟩
  · exact (fin2_east (F a) (G a 0) (G a (d - 1)) (G a d)).trans (hG a d)
  · exact (fin2_row (F (a - 1)) (G (a - 1) 0) (F a) (G a 0)).trans (hF a)

/-- A `Fin 2` table: a + b = 0 gives a = b. -/
private theorem fin2_eq_of_add_eq_zero (a b : Fin 2) (h : a + b = 0) : a = b := by
  revert a b
  decide

/-- A tile-mate step keeps the cell and joins two sides that share a corner (a table over tiles and sides). -/
private theorem mate_common_corner (T : Configuration) (z : LatticeHalfEdge) :
    cornerLow (T.internal z) = cornerLow z ∨ cornerLow (T.internal z) = cornerHigh z ∨
      cornerHigh (T.internal z) = cornerLow z ∨ cornerHigh (T.internal z) = cornerHigh z := by
  obtain ⟨x, s⟩ := z
  show cornerLow ⟨x, (T x).mate s⟩ = cornerLow ⟨x, s⟩ ∨ cornerLow ⟨x, (T x).mate s⟩ = cornerHigh ⟨x, s⟩ ∨
    cornerHigh ⟨x, (T x).mate s⟩ = cornerLow ⟨x, s⟩ ∨ cornerHigh ⟨x, (T x).mate s⟩ = cornerHigh ⟨x, s⟩
  generalize T x = t
  cases t <;> cases s <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))

/-- One cross or tile-mate step to a side with mark 0 keeps a bit carried by both ends. -/
private theorem step_keeps_bit (μ : LatticeHalfEdge → Fin 2) (f : Cell → Fin 2)
    (hf : ∀ z : LatticeHalfEdge, f (cornerLow z) + f (cornerHigh z) = μ z) (T : Configuration)
    (z z' : LatticeHalfEdge) (hstep : z' = cross z ∨ z' = T.internal z) (hz' : μ z' = 0) (β : Fin 2)
    (hlow : f (cornerLow z) = β) (hhigh : f (cornerHigh z) = β) :
    f (cornerLow z') = β ∧ f (cornerHigh z') = β := by
  have e : f (cornerLow z') = f (cornerHigh z') := fin2_eq_of_add_eq_zero _ _ ((hf z').trans hz')
  rcases hstep with rfl | rfl
  · obtain ⟨e₁, e₂⟩ := corner_ends_cross z
    rw [e₁, e₂]
    exact ⟨hlow, hhigh⟩
  · rcases mate_common_corner T z with h | h | h | h
    · refine ⟨?_, ?_⟩
      · rw [h]
        exact hlow
      · rw [← e, h]
        exact hlow
    · refine ⟨?_, ?_⟩
      · rw [h]
        exact hhigh
      · rw [← e, h]
        exact hhigh
    · refine ⟨?_, ?_⟩
      · rw [e, h]
        exact hlow
      · rw [h]
        exact hlow
    · refine ⟨?_, ?_⟩
      · rw [e, h]
        exact hhigh
      · rw [h]
        exact hhigh

/-- **The potential is constant along a path of unmarked sides.** Let f be a potential of μ (the value of every side
is the sum of f at its two ends) and T any tiling. Along a finite sequence p 0, …, p n of half-edges in which each
step is a cross step or a tile-mate step of T and every half-edge has μ = 0, both ends of the side of p n carry the
value of f at the low end of the side of p 0. -/
theorem potential_constant_on_unmarked_path (μ : LatticeHalfEdge → Fin 2) (f : Cell → Fin 2)
    (hf : ∀ z : LatticeHalfEdge, f (cornerLow z) + f (cornerHigh z) = μ z) (T : Configuration)
    (p : Nat → LatticeHalfEdge) (n : Nat)
    (hstep : ∀ i : Nat, i < n → (p (i + 1) = cross (p i) ∨ p (i + 1) = T.internal (p i)))
    (hzero : ∀ i : Nat, i ≤ n → μ (p i) = 0) :
    f (cornerLow (p n)) = f (cornerLow (p 0)) ∧ f (cornerHigh (p n)) = f (cornerLow (p 0)) := by
  have key : ∀ i : Nat, i ≤ n →
      f (cornerLow (p i)) = f (cornerLow (p 0)) ∧ f (cornerHigh (p i)) = f (cornerLow (p 0)) := by
    intro i
    induction i with
    | zero =>
      intro h0
      exact ⟨rfl, (fin2_eq_of_add_eq_zero _ _ ((hf (p 0)).trans (hzero 0 h0))).symm⟩
    | succ k ih =>
      intro hk
      obtain ⟨h₁, h₂⟩ := ih (Nat.le_of_succ_le hk)
      exact step_keeps_bit μ f hf T (p k) (p (k + 1)) (hstep k (Nat.lt_of_succ_le hk)) (hzero (k + 1) hk) _ h₁ h₂
  exact key n (Nat.le_refl n)

/-- **The potential is constant along an unmarked curve.** Let f be a potential of μ and T any tiling. If μ vanishes
on the whole curve of the half-edge g in T, then both ends of the side of every half-edge of that curve carry the
value of f at the low end of the side of g. -/
theorem potential_constant_on_unmarked_component (μ : LatticeHalfEdge → Fin 2) (f : Cell → Fin 2)
    (hf : ∀ z : LatticeHalfEdge, f (cornerLow z) + f (cornerHigh z) = μ z) (T : Configuration)
    (g : LatticeHalfEdge) (hzero : ∀ z : LatticeHalfEdge, T.CurveConnected g z → μ z = 0) (z : LatticeHalfEdge)
    (hz : T.CurveConnected g z) :
    f (cornerLow z) = f (cornerLow g) ∧ f (cornerHigh z) = f (cornerLow g) := by
  induction hz with
  | refl => exact ⟨rfl, (fin2_eq_of_add_eq_zero _ _ ((hf g).trans (hzero g (.refl g)))).symm⟩
  | @segment y hc ih => exact step_keeps_bit μ f hf T y _ (Or.inl rfl) (hzero _ hc.segment) _ ih.1 ih.2
  | @repairing y hc ih => exact step_keeps_bit μ f hf T y _ (Or.inr rfl) (hzero _ hc.repairing) _ ih.1 ih.2

#print axioms corner_ends_table
#print axioms corner_ends_physical
#print axioms corner_ends_cross
#print axioms exists_two_sided_primitive
#print axioms exists_corner_potential
#print axioms potential_constant_on_unmarked_path
#print axioms potential_constant_on_unmarked_component

end TurmiteLean.Highways.PlateauFourArcReduction
