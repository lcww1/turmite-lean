import TurmiteLean.Highways.PlateauSixLap.MirrorCrossings
import TurmiteLean.Highways.PlateauFirstContact.Bounds
import TurmiteLean.Parity.ChangeLabelBalance
import TurmiteLean.Parity.BoundedReturns

/-!
# Row-zero second-bit preservation (Part I)

For odd returns `u < v` of the blank LLRR start with equal return data (`BlankReturnDataEq u v`), with no further
premise and no bound on `v − u`:

* `second_bit_preserved`: on every row-zero cell `(i, 0)` the second bit `(c / 2) % 2` of the cumulative counter of
  the east and of the west half-edge is the same at the two returns;
* `nonsupport_four_dvd` (C′): an east or west half-edge of a row-zero cell whose label difference is zero has edge
  weight divisible by four;
* `off_mask_four_dvd` (C): off the return mask both the east and the west weight of a row-zero cell are divisible by
  four.

**Definitions** (transparent): `countAt t p` is the actual cumulative counter of `p` at the blank return `t`;
`edgeWeight u v p` and `visitTotal u v x` are the natural-number increments over `[u, v)`. Monotonicity
(`countAt_mono`, `blankVisitTotal_mono`) and the update identities (`countAt_add_edgeWeight`,
`blankVisitTotal_add_visitTotal`) are proved.

**Route.** At each row-zero cell the label difference vanishes on the south side (the fourth conjunct of
`blank_returns_classification`), so by arc constancy it vanishes on all sides off the mask, and on the mask exactly
one of east and west carries 1. On the mask the other side is the tile mate of south at `u`; the cell has no visits
on lap `u` (`returnMask_visitCount_zero`), so anchor D (`anchorD_arc`) gives its actual crossing bit zero at `u`, and
its label difference zero gives the same at `v`. Hence the carry of the two low east/west counter bits is the same at
`u` and `v` on every row-zero cell. Their sum is `blankVisitTotal`, whose residue mod 4 is the symbol; equal rotors
give equal second bits of the sums, so the west second bit is preserved exactly when the east one is. The east
counter of `(i, 0)` is the west counter of `(i + 1, 0)`, and far to the west both counters vanish at both returns
(equal visited sets), so preservation propagates along the row. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact
open Classical

/-! ## Definitions -/

/-- The actual cumulative counter of the half-edge `p` at the blank return `t`. -/
noncomputable def countAt (t : Nat) (p : LatticeHalfEdge) : Nat :=
  (Parity.W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport t)).counters p

/-- The edge weight over `[u, v)`: the natural-number increment of the counter. -/
noncomputable def edgeWeight (u v : Nat) (p : LatticeHalfEdge) : Nat := countAt v p - countAt u p

/-- The visit total over `[u, v)`: the natural-number increment of `blankVisitTotal`. -/
noncomputable def visitTotal (u v : Nat) (x : Cell) : Nat := blankVisitTotal v x - blankVisitTotal u x

/-! ## Bridges, monotonicity and update identities -/

theorem countAt_eq (t : Nat) (p : LatticeHalfEdge) : countAt t p = countersIter t Parity.blank zeroCounters p := by
  unfold countAt
  rw [W_returnTime_counters Parity.blank blank_blockAligned t]

theorem countAt_mono {u v : Nat} (huv : u ≤ v) (p : LatticeHalfEdge) : countAt u p ≤ countAt v p := by
  rcases Nat.lt_or_eq_of_le huv with hlt | heq
  · exact W_counters_mono _ p
      (Nat.le_of_lt (returnTime_lt_of_lt Parity.blank blank_blockAligned.finiteRotorSupport hlt))
  · rw [heq]; exact Nat.le_refl _

theorem countAt_add_edgeWeight {u v : Nat} (huv : u ≤ v) (p : LatticeHalfEdge) :
    countAt u p + edgeWeight u v p = countAt v p := by
  unfold edgeWeight
  have := countAt_mono huv p
  omega

theorem blankVisitTotal_eq_count (t : Nat) (c : Cell) :
    blankVisitTotal t c = countAt t ⟨c, Side.east⟩ + countAt t ⟨c, Side.west⟩ := by
  rw [countAt_eq, countAt_eq]
  exact blankVisitTotal_eq_east_add_west t c

theorem blankVisitTotal_mono {u v : Nat} (huv : u ≤ v) (c : Cell) : blankVisitTotal u c ≤ blankVisitTotal v c := by
  rw [blankVisitTotal_eq_count, blankVisitTotal_eq_count]
  have := countAt_mono huv ⟨c, Side.east⟩
  have := countAt_mono huv ⟨c, Side.west⟩
  omega

theorem blankVisitTotal_add_visitTotal {u v : Nat} (huv : u ≤ v) (c : Cell) :
    blankVisitTotal u c + visitTotal u v c = blankVisitTotal v c := by
  unfold visitTotal
  have := blankVisitTotal_mono huv c
  omega

theorem visitTotal_eq_east_add_west {u v : Nat} (huv : u ≤ v) (c : Cell) :
    visitTotal u v c = edgeWeight u v ⟨c, Side.east⟩ + edgeWeight u v ⟨c, Side.west⟩ := by
  unfold visitTotal edgeWeight
  rw [blankVisitTotal_eq_count, blankVisitTotal_eq_count]
  have := countAt_mono huv ⟨c, Side.east⟩
  have := countAt_mono huv ⟨c, Side.west⟩
  omega

/-- The value of the label difference: the sum of the two low counter bits, mod 2. -/
theorem delta_val (u v : Nat) (q : LatticeHalfEdge) :
    (labelDifference u v q).val = (countAt u q % 2 + countAt v q % 2) % 2 := by
  show (historyParity Parity.blank blank_blockAligned u q + historyParity Parity.blank blank_blockAligned v q).val = _
  rw [Fin.val_add]
  rfl

theorem history_val (t : Nat) (q : LatticeHalfEdge) :
    (historyParity Parity.blank blank_blockAligned t q).val = countAt t q % 2 := rfl

/-- The shared east/west edge of two row neighbours. -/
theorem countAt_east_eq_west (t : Nat) (i : Int) :
    countAt t ⟨(i, 0), Side.east⟩ = countAt t ⟨(i + 1, 0), Side.west⟩ := by
  rw [countAt_eq, countAt_eq]
  exact blank_counters_east_eq_west t i 0

/-! ## Row-zero label differences -/

theorem delta_south (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int) :
    labelDifference u v ⟨(i, 0), Side.south⟩ = 0 := by
  obtain ⟨hV, hrot, hrec⟩ := (blankReturnDataEq_iff u v).mp h
  exact (blank_returns_classification u v hu hv hV hrot hrec).2.2.2.1 (axisHalfEdge i)
    (meetsLine_of_onLine _ _ (onMirrorLine_axisHalfEdge i))

theorem mask_sum' (u v : Nat) (x : Cell) :
    (returnMask u v x → entryLabelSum (labelDifference u v) x = 1) ∧
    (¬ returnMask u v x → entryLabelSum (labelDifference u v) x % 2 = 0) := by
  unfold returnMask changeMask entryLabelSum
  generalize labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = a
  generalize labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = b
  have la := a.isLt; have lb := b.isLt
  constructor
  · intro h
    have : a.val ≠ b.val := fun e => h (Fin.ext e)
    omega
  · intro h
    have : a = b := Classical.byContradiction h
    subst this
    omega

/-- At a row-zero cell: δ(N) carries the entry sum, which is also δ(E) + δ(W). -/
theorem row_delta (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int) :
    entryLabelSum (labelDifference u v) (i, 0) = (labelDifference u v ⟨(i, 0), Side.north⟩).val ∧
    entryLabelSum (labelDifference u v) (i, 0) =
      (labelDifference u v ⟨(i, 0), Side.east⟩).val + (labelDifference u v ⟨(i, 0), Side.west⟩).val := by
  have adm := labelDifference_admissible u v hu hv h
  have e1 := entryLabelSum_eq_north_add_south _ _ (i, 0) adm.arc_constant
  have e2 := entryLabelSum_eq_east_add_west _ _ (i, 0) adm.arc_constant
  have hs : (labelDifference u v ⟨(i, 0), Side.south⟩).val = 0 := by
    rw [delta_south u v hu hv h i]; rfl
  omega

/-- Off the mask, δ vanishes on the east and west sides of a row-zero cell. -/
theorem off_mask_delta (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int)
    (hx : ¬ returnMask u v (i, 0)) :
    labelDifference u v ⟨(i, 0), Side.east⟩ = 0 ∧ labelDifference u v ⟨(i, 0), Side.west⟩ = 0 := by
  obtain ⟨e1, e2⟩ := row_delta u v hu hv h i
  have m := (mask_sum' u v (i, 0)).2 hx
  have lN := (labelDifference u v ⟨(i, 0), Side.north⟩).isLt
  have lE := (labelDifference u v ⟨(i, 0), Side.east⟩).isLt
  have lW := (labelDifference u v ⟨(i, 0), Side.west⟩).isLt
  constructor <;> apply Fin.ext <;> show _ = 0 <;> omega

theorem tile_cases (T : Tile) :
    (T.mate Side.north = Side.east ∧ T.mate Side.west = Side.south) ∨
    (T.mate Side.north = Side.west ∧ T.mate Side.east = Side.south) := by
  cases T <;> decide

/-- **The carry of the low east/west bits is the same at both returns**, at every row-zero cell. -/
theorem carry_eq (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int) :
    (countAt u ⟨(i, 0), Side.east⟩ % 2 + countAt u ⟨(i, 0), Side.west⟩ % 2) / 2 =
      (countAt v ⟨(i, 0), Side.east⟩ % 2 + countAt v ⟨(i, 0), Side.west⟩ % 2) / 2 := by
  have dE := delta_val u v ⟨(i, 0), Side.east⟩
  have dW := delta_val u v ⟨(i, 0), Side.west⟩
  by_cases hm : returnMask u v (i, 0)
  · obtain ⟨e1, e2⟩ := row_delta u v hu hv h i
    have m := (mask_sum' u v (i, 0)).1 hm
    have adm := labelDifference_admissible u v hu hv h
    have hz := returnMask_visitCount_zero u v hu hv h _ hm
    have hng : ∀ s : Side, ¬ OnGamma (lapIter u Parity.blank) ⟨(i, 0), s⟩ := by
      intro s hg
      have := (gammaCell_iff _ _).mp ⟨s, hg⟩
      omega
    have hN : labelDifference u v ⟨(i, 0), (tiling (lapIter u Parity.blank) (i, 0)).mate Side.north⟩ =
        labelDifference u v ⟨(i, 0), Side.north⟩ := adm.arc_constant ⟨(i, 0), Side.north⟩
    rcases tile_cases (tiling (lapIter u Parity.blank) (i, 0)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hN
      have hNv := congrArg Fin.val hN
      have hW0 : historyParity Parity.blank blank_blockAligned u ⟨(i, 0), Side.west⟩ = 0 :=
        anchorD_arc Parity.blank blank_blockAligned blank_reflInvariant u (i, 0) Side.west (hng _)
          (Or.inr (by rw [h2]; exact onMirrorLine_axisHalfEdge i))
      have hW0v := congrArg Fin.val hW0
      rw [history_val] at hW0v
      have h0 : (0 : Parity).val = 0 := rfl
      omega
    · rw [h1] at hN
      have hNv := congrArg Fin.val hN
      have hE0 : historyParity Parity.blank blank_blockAligned u ⟨(i, 0), Side.east⟩ = 0 :=
        anchorD_arc Parity.blank blank_blockAligned blank_reflInvariant u (i, 0) Side.east (hng _)
          (Or.inr (by rw [h2]; exact onMirrorLine_axisHalfEdge i))
      have hE0v := congrArg Fin.val hE0
      rw [history_val] at hE0v
      have h0 : (0 : Parity).val = 0 := rfl
      omega
  · obtain ⟨hE, hW⟩ := off_mask_delta u v hu hv h i hm
    rw [hE] at dE
    rw [hW] at dW
    have h0 : (0 : Parity).val = 0 := rfl
    omega

/-- Equal rotors give equal second bits of the visit totals. -/
theorem rotor_bit (u v : Nat) (h : BlankReturnDataEq u v) (x : Cell) :
    (blankVisitTotal u x % 4 < 2 ↔ blankVisitTotal v x % 4 < 2) := by
  obtain ⟨_, hrot, _⟩ := (blankReturnDataEq_iff u v).mp h
  have hr := hrot x
  rw [← blank_symbol_val_eq_visitTotal_mod_four u x, ← blank_symbol_val_eq_visitTotal_mod_four v x]
  unfold rotorOf at hr
  by_cases ha : (lapIter u Parity.blank x).val < 2 <;> by_cases hb : (lapIter v Parity.blank x).val < 2 <;>
    simp [ha, hb] at hr ⊢

/-- **At each row-zero cell, the west second bit is preserved exactly when the east one is.** -/
theorem west_iff_east (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int) :
    ((countAt u ⟨(i, 0), Side.west⟩ / 2) % 2 = (countAt v ⟨(i, 0), Side.west⟩ / 2) % 2 ↔
      (countAt u ⟨(i, 0), Side.east⟩ / 2) % 2 = (countAt v ⟨(i, 0), Side.east⟩ / 2) % 2) := by
  have c := carry_eq u v hu hv h i
  have r := rotor_bit u v h (i, 0)
  rw [blankVisitTotal_eq_count, blankVisitTotal_eq_count] at r
  omega

/-- Far to the west, every counter of a row-zero cell is zero at both returns. -/
theorem far_west_zero (u v : Nat) (h : BlankReturnDataEq u v) :
    ∃ B : Nat, ∀ i : Int, i ≤ -(B : Int) → ∀ s : Side, countAt u ⟨(i, 0), s⟩ = 0 ∧ countAt v ⟨(i, 0), s⟩ = 0 := by
  obtain ⟨hV, _, _⟩ := (blankReturnDataEq_iff u v).mp h
  obtain ⟨L, hL⟩ := exists_visited_list u
  obtain ⟨B, hB⟩ := exists_int_bound_on_list L (fun c => -c.1)
  refine ⟨B, fun i hi s => ?_⟩
  have hu0 : visitedIter u Parity.blank emptyVisited (i, 0) = false := by
    cases hvis : visitedIter u Parity.blank emptyVisited (i, 0) with
    | false => rfl
    | true =>
      have := hB _ ((hL _).mp hvis)
      simp at this
      omega
  have hv0 : visitedIter v Parity.blank emptyVisited (i, 0) = false := by rw [← hV]; exact hu0
  rw [countAt_eq, countAt_eq]
  exact ⟨(blank_unvisited_counters_zero u (i, 0) hu0 s).1, (blank_unvisited_counters_zero v (i, 0) hv0 s).1⟩

theorem west_bit_all (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int) :
    (countAt u ⟨(i, 0), Side.west⟩ / 2) % 2 = (countAt v ⟨(i, 0), Side.west⟩ / 2) % 2 := by
  obtain ⟨B, hB⟩ := far_west_zero u v h
  have base : ∀ n : Nat,
      (countAt u ⟨(-(B : Int) + n, 0), Side.west⟩ / 2) % 2 = (countAt v ⟨(-(B : Int) + n, 0), Side.west⟩ / 2) % 2 := by
    intro n
    induction n with
    | zero =>
      have := hB (-(B : Int) + ((0 : Nat) : Int)) (by omega) Side.west
      rw [this.1, this.2]
    | succ n ih =>
      have e1 := (west_iff_east u v hu hv h _).mp ih
      rw [countAt_east_eq_west, countAt_east_eq_west] at e1
      have e : -(B : Int) + ((n + 1 : Nat) : Int) = (-(B : Int) + (n : Int)) + 1 := by omega
      rw [e]
      exact e1
  by_cases hi : i ≤ -(B : Int)
  · have := hB i hi Side.west
    rw [this.1, this.2]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i + (B : Int) by omega)
    have e : i = -(B : Int) + (n : Int) := by omega
    rw [e]
    exact base n

/-! ## Public statements of Part I -/

/-- **Second-bit preservation.** On every row-zero cell, the second bit of the cumulative east and west counters is
the same at the two returns. -/
theorem second_bit_preserved (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    ∀ (i : Int) (s : Side), (s = Side.east ∨ s = Side.west) →
      (countAt u ⟨(i, 0), s⟩ / 2) % 2 = (countAt v ⟨(i, 0), s⟩ / 2) % 2 := by
  have _ := huv
  intro i s hs
  rcases hs with rfl | rfl
  · exact (west_iff_east u v hu hv h i).mp (west_bit_all u v hu hv h i)
  · exact west_bit_all u v hu hv h i

/-- **C′.** An east or west half-edge of a row-zero cell with zero label difference has weight divisible by 4
(including a non-supporting edge between adjacent mask cells). -/
theorem nonsupport_four_dvd (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    ∀ (i : Int) (s : Side), (s = Side.east ∨ s = Side.west) →
      labelDifference u v ⟨(i, 0), s⟩ = 0 → 4 ∣ edgeWeight u v ⟨(i, 0), s⟩ := by
  intro i s hs hd
  have b2 := second_bit_preserved u v hu hv huv h i s hs
  have d := delta_val u v ⟨(i, 0), s⟩
  rw [hd] at d
  have h0 : (0 : Parity).val = 0 := rfl
  unfold edgeWeight
  omega

/-- **C.** Off the return mask, the east and west weights of a row-zero cell are divisible by 4. -/
theorem off_mask_four_dvd (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    ∀ i : Int, ¬ returnMask u v (i, 0) →
      4 ∣ edgeWeight u v ⟨(i, 0), Side.east⟩ ∧ 4 ∣ edgeWeight u v ⟨(i, 0), Side.west⟩ := by
  intro i hx
  obtain ⟨hE, hW⟩ := off_mask_delta u v hu hv h i hx
  exact ⟨nonsupport_four_dvd u v hu hv huv h i Side.east (Or.inl rfl) hE,
    nonsupport_four_dvd u v hu hv huv h i Side.west (Or.inr rfl) hW⟩

end TurmiteLean.Highways.PlateauRowZero
