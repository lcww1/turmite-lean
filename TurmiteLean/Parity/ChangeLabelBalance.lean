import TurmiteLean.Parity.ChangeSymbols
import TurmiteLean.Parity.VisitFluxRuns

/-!
# Finite balance of the change labels (item 4)

Item 4 of the m6-collision-constraints commission (`docs/m6_collision_constraints_instruction_verbatim.md`). For a
label change δ, d₁(x) and d₂(x) are the values of δ on the two entry sides `(entryPair (oddColour x)).1` and
`(entryPair (oddColour x)).2` of the cell x, exactly as in the reviewed `changeMask`. `entryLabelSum δ x` is the
ordinary sum d₁(x).val + d₂(x).val of their natural representatives: two labels equal to 1 contribute 2 to it,
although their `Parity` sum is 0.

* The local identities, for any δ constant on the tile arcs of `tiling σ` (`∀ p, δ ((tiling σ).internal p) =
  δ p` is their only hypothesis): `label_north_south_eq_east_west` (a helper: each tile pairs north with one of
  east, west and south with the other — a closed table over `Tile`), then `entryLabelSum_eq_north_add_south` and
  `entryLabelSum_eq_east_add_west` through the reviewed entry-side convention (north and south at an even cell,
  east and west at an odd one). These are equalities of natural numbers; no `Parity` addition occurs in them.
* The finite telescoping identities, from cross-consistency (`∀ p, δ (cross p) = δ p`) and arc constancy only:
  `column_label_flux` along (j, y₀ + a), a < L, equal to δ⟨(j, y₀), south⟩.val − (−1)^L · δ⟨(j, y₀ + L),
  south⟩.val in `Int` (both boundary terms kept), and `row_label_flux` with the west edges of (x₀ + a, y); both
  through the reviewed `alternatingSum_telescope`.
* Zero balance. `column_label_balance_of_zero_boundary` and `row_label_balance_of_zero_boundary` (helpers): both
  boundary labels zero. For an `AdmissibleChange`, `column_label_balance` and `row_label_balance` on an interval
  whose two bounding cells are unvisited: the lower boundary label comes from the `unvisited_zero` field at the
  lower cell and cross-consistency, the upper one from `unvisited_zero` at the upper cell — both are DERIVED, not
  assumed. `column_run_label_balance` and `row_run_label_balance` restate them for the reviewed
  `MaximalColumnRun` and `MaximalRowRun`.

The balance is derived from the local identities and the two zero boundary labels; it is not a new invariant, and
no component, residual curve, planar potential, Jordan argument or enumeration enters. The fields `gamma_zero`,
`next_gamma_zero` and `companion_zero` are not used. Sums are in `Int` with explicit casts; L = 0 and arbitrary
integer coordinates are included.
-/

namespace TurmiteLean.Parity
open Classical

/-- **d₁(x).val + d₂(x).val**: the ordinary sum of the natural representatives of δ on the two entry sides of x. -/
def entryLabelSum (δ : Labels) (x : Cell) : Nat :=
  (δ ⟨x, (entryPair (oddColour x)).1⟩).val + (δ ⟨x, (entryPair (oddColour x)).2⟩).val

/-- **The tile pairings** (a helper): for δ constant on the tile arcs of `tiling σ`, the north-plus-south label sum
of a cell equals its east-plus-west label sum. -/
theorem label_north_south_eq_east_west : ∀ (σ : SymbolField) (δ : Labels) (x : Cell), (∀ p, δ ((tiling σ).internal p) = δ p) → (δ ⟨x, Side.north⟩).val + (δ ⟨x, Side.south⟩).val = (δ ⟨x, Side.east⟩).val + (δ ⟨x, Side.west⟩).val := by
  intro σ δ x harc
  have hT : ∀ T : Tile, (T.mate Side.north = Side.east ∧ T.mate Side.south = Side.west) ∨
      (T.mate Side.north = Side.west ∧ T.mate Side.south = Side.east) := by
    intro T
    cases T <;> decide
  have hn : δ ⟨x, (tiling σ x).mate Side.north⟩ = δ ⟨x, Side.north⟩ := harc ⟨x, Side.north⟩
  have hs : δ ⟨x, (tiling σ x).mate Side.south⟩ = δ ⟨x, Side.south⟩ := harc ⟨x, Side.south⟩
  rcases hT (tiling σ x) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hn
    rw [h2] at hs
    rw [← hn, ← hs]
  · rw [h1] at hn
    rw [h2] at hs
    rw [← hn, ← hs]
    exact Nat.add_comm _ _

/-- **Item 4, north plus south**: for δ constant on the tile arcs, d₁(x).val + d₂(x).val is the north-plus-south
label sum (at an even cell these are the two entry sides; at an odd cell by the tile pairings). -/
theorem entryLabelSum_eq_north_add_south : ∀ (σ : SymbolField) (δ : Labels) (x : Cell), (∀ p, δ ((tiling σ).internal p) = δ p) → entryLabelSum δ x = (δ ⟨x, Side.north⟩).val + (δ ⟨x, Side.south⟩).val := by
  intro σ δ x harc
  show (δ ⟨x, (entryPair (oddColour x)).1⟩).val + (δ ⟨x, (entryPair (oddColour x)).2⟩).val = _
  cases oddColour x with
  | false => rfl
  | true => exact (label_north_south_eq_east_west σ δ x harc).symm

/-- **Item 4, east plus west**: for δ constant on the tile arcs, d₁(x).val + d₂(x).val is the east-plus-west label
sum (at an odd cell these are the two entry sides; at an even cell by the tile pairings). -/
theorem entryLabelSum_eq_east_add_west : ∀ (σ : SymbolField) (δ : Labels) (x : Cell), (∀ p, δ ((tiling σ).internal p) = δ p) → entryLabelSum δ x = (δ ⟨x, Side.east⟩).val + (δ ⟨x, Side.west⟩).val := by
  intro σ δ x harc
  show (δ ⟨x, (entryPair (oddColour x)).1⟩).val + (δ ⟨x, (entryPair (oddColour x)).2⟩).val = _
  cases oddColour x with
  | false => exact label_north_south_eq_east_west σ δ x harc
  | true => rfl

/-- **Item 4, the finite telescoping identity along a column**, both boundary terms retained: the north label of
(j, y₀ + a) is the south label of (j, y₀ + a + 1) by cross-consistency. -/
theorem column_label_flux : ∀ (σ : SymbolField) (δ : Labels) (L : Nat) (j y₀ : Int), (∀ p, δ (cross p) = δ p) → (∀ p, δ ((tiling σ).internal p) = δ p) → alternatingSum L (fun a => (entryLabelSum δ (j, y₀ + (a : Int)) : Int)) = ((δ ⟨(j, y₀), Side.south⟩).val : Int) - (-1 : Int) ^ L * ((δ ⟨(j, y₀ + (L : Int)), Side.south⟩).val : Int) := by
  intro σ δ L j y₀ hcross harc
  have h0 : y₀ + ((0 : Nat) : Int) = y₀ := Int.add_zero y₀
  have hS0 : δ ⟨(j, y₀ + ((0 : Nat) : Int)), Side.south⟩ = δ ⟨(j, y₀), Side.south⟩ := by
    rw [h0]
  rw [← hS0]
  exact alternatingSum_telescope L (fun a => (entryLabelSum δ (j, y₀ + (a : Int)) : Int))
    (fun a => ((δ ⟨(j, y₀ + (a : Int)), Side.south⟩).val : Int))
    (fun a _ => by
      have h1 := entryLabelSum_eq_north_add_south σ δ (j, y₀ + (a : Int)) harc
      have h2 : δ ⟨(j, y₀ + (a : Int) + 1), Side.south⟩ = δ ⟨(j, y₀ + (a : Int)), Side.north⟩ :=
        hcross ⟨(j, y₀ + (a : Int)), Side.north⟩
      have h3 : y₀ + (a : Int) + 1 = y₀ + ((a + 1 : Nat) : Int) := by omega
      rw [h3] at h2
      have h4 := congrArg Fin.val h2
      show ((entryLabelSum δ (j, y₀ + (a : Int)) : Nat) : Int) =
        ((δ ⟨(j, y₀ + (a : Int)), Side.south⟩).val : Int) +
          ((δ ⟨(j, y₀ + ((a + 1 : Nat) : Int)), Side.south⟩).val : Int)
      omega)

/-- **Item 4, the finite telescoping identity along a row**, both boundary terms retained (west edges): the east
label of (x₀ + a, y) is the west label of (x₀ + a + 1, y) by cross-consistency. -/
theorem row_label_flux : ∀ (σ : SymbolField) (δ : Labels) (L : Nat) (x₀ y : Int), (∀ p, δ (cross p) = δ p) → (∀ p, δ ((tiling σ).internal p) = δ p) → alternatingSum L (fun a => (entryLabelSum δ (x₀ + (a : Int), y) : Int)) = ((δ ⟨(x₀, y), Side.west⟩).val : Int) - (-1 : Int) ^ L * ((δ ⟨(x₀ + (L : Int), y), Side.west⟩).val : Int) := by
  intro σ δ L x₀ y hcross harc
  have h0 : x₀ + ((0 : Nat) : Int) = x₀ := Int.add_zero x₀
  have hW0 : δ ⟨(x₀ + ((0 : Nat) : Int), y), Side.west⟩ = δ ⟨(x₀, y), Side.west⟩ := by
    rw [h0]
  rw [← hW0]
  exact alternatingSum_telescope L (fun a => (entryLabelSum δ (x₀ + (a : Int), y) : Int))
    (fun a => ((δ ⟨(x₀ + (a : Int), y), Side.west⟩).val : Int))
    (fun a _ => by
      have h1 := entryLabelSum_eq_east_add_west σ δ (x₀ + (a : Int), y) harc
      have h2 : δ ⟨(x₀ + (a : Int) + 1, y), Side.west⟩ = δ ⟨(x₀ + (a : Int), y), Side.east⟩ :=
        hcross ⟨(x₀ + (a : Int), y), Side.east⟩
      have h3 : x₀ + (a : Int) + 1 = x₀ + ((a + 1 : Nat) : Int) := by omega
      rw [h3] at h2
      have h4 := congrArg Fin.val h2
      show ((entryLabelSum δ (x₀ + (a : Int), y) : Nat) : Int) =
        ((δ ⟨(x₀ + (a : Int), y), Side.west⟩).val : Int) +
          ((δ ⟨(x₀ + ((a + 1 : Nat) : Int), y), Side.west⟩).val : Int)
      omega)

/-- **Zero balance from two zero boundary labels, along a column** (a helper): both boundary terms of
`column_label_flux` vanish. -/
theorem column_label_balance_of_zero_boundary : ∀ (σ : SymbolField) (δ : Labels) (L : Nat) (j y₀ : Int), (∀ p, δ (cross p) = δ p) → (∀ p, δ ((tiling σ).internal p) = δ p) → δ ⟨(j, y₀), Side.south⟩ = 0 → δ ⟨(j, y₀ + (L : Int)), Side.south⟩ = 0 → alternatingSum L (fun a => (entryLabelSum δ (j, y₀ + (a : Int)) : Int)) = 0 := by
  intro σ δ L j y₀ hcross harc h0 hL
  have hz : ((0 : Parity).val : Int) = 0 := rfl
  rw [column_label_flux σ δ L j y₀ hcross harc, h0, hL, hz, Int.mul_zero, Int.sub_zero]

/-- **Zero balance from two zero boundary labels, along a row** (a helper): both boundary terms of `row_label_flux`
vanish. -/
theorem row_label_balance_of_zero_boundary : ∀ (σ : SymbolField) (δ : Labels) (L : Nat) (x₀ y : Int), (∀ p, δ (cross p) = δ p) → (∀ p, δ ((tiling σ).internal p) = δ p) → δ ⟨(x₀, y), Side.west⟩ = 0 → δ ⟨(x₀ + (L : Int), y), Side.west⟩ = 0 → alternatingSum L (fun a => (entryLabelSum δ (x₀ + (a : Int), y) : Int)) = 0 := by
  intro σ δ L x₀ y hcross harc h0 hL
  have hz : ((0 : Parity).val : Int) = 0 := rfl
  rw [row_label_flux σ δ L x₀ y hcross harc, h0, hL, hz, Int.mul_zero, Int.sub_zero]

/-- **Item 4, zero balance on a column interval bounded by unvisited cells**, for an admissible change: the north
label of the unvisited lower cell (j, y₀ − 1) is 0 (`unvisited_zero`) and is the south label of (j, y₀)
(cross-consistency); the south label of the unvisited upper cell (j, y₀ + L) is 0 (`unvisited_zero`). -/
theorem column_label_balance : ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (j y₀ : Int), AdmissibleChange σ V δ → V (j, y₀ - 1) = false → V (j, y₀ + (L : Int)) = false → alternatingSum L (fun a => (entryLabelSum δ (j, y₀ + (a : Int)) : Int)) = 0 := by
  intro σ V δ L j y₀ hδ hlow hup
  have hb : δ ⟨(j, y₀ - 1), Side.north⟩ = 0 := hδ.unvisited_zero (j, y₀ - 1) hlow Side.north
  have hc : δ ⟨(j, y₀ - 1 + 1), Side.south⟩ = δ ⟨(j, y₀ - 1), Side.north⟩ :=
    hδ.cross_consistent ⟨(j, y₀ - 1), Side.north⟩
  have he : y₀ - 1 + 1 = y₀ := by omega
  rw [he, hb] at hc
  exact column_label_balance_of_zero_boundary σ δ L j y₀ hδ.cross_consistent hδ.arc_constant hc
    (hδ.unvisited_zero (j, y₀ + (L : Int)) hup Side.south)

/-- **Item 4, zero balance on a row interval bounded by unvisited cells**, for an admissible change: the east label
of the unvisited left cell (x₀ − 1, y) is 0 and is the west label of (x₀, y); the west label of the unvisited right
cell (x₀ + L, y) is 0. -/
theorem row_label_balance : ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (x₀ y : Int), AdmissibleChange σ V δ → V (x₀ - 1, y) = false → V (x₀ + (L : Int), y) = false → alternatingSum L (fun a => (entryLabelSum δ (x₀ + (a : Int), y) : Int)) = 0 := by
  intro σ V δ L x₀ y hδ hlow hup
  have hb : δ ⟨(x₀ - 1, y), Side.east⟩ = 0 := hδ.unvisited_zero (x₀ - 1, y) hlow Side.east
  have hc : δ ⟨(x₀ - 1 + 1, y), Side.west⟩ = δ ⟨(x₀ - 1, y), Side.east⟩ :=
    hδ.cross_consistent ⟨(x₀ - 1, y), Side.east⟩
  have he : x₀ - 1 + 1 = x₀ := by omega
  rw [he, hb] at hc
  exact row_label_balance_of_zero_boundary σ δ L x₀ y hδ.cross_consistent hδ.arc_constant hc
    (hδ.unvisited_zero (x₀ + (L : Int), y) hup Side.west)

/-- **Item 4 for the reviewed maximal column runs**: the two bounding cells of the run are unvisited. -/
theorem column_run_label_balance : ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (j y₀ : Int), AdmissibleChange σ V δ → MaximalColumnRun V j y₀ L → alternatingSum L (fun a => (entryLabelSum δ (j, y₀ + (a : Int)) : Int)) = 0 :=
  fun σ V δ L j y₀ hδ hrun => column_label_balance σ V δ L j y₀ hδ hrun.2.1 hrun.2.2

/-- **Item 4 for the reviewed maximal row runs**: the two bounding cells of the run are unvisited. -/
theorem row_run_label_balance : ∀ (σ : SymbolField) (V : Cell → Bool) (δ : Labels) (L : Nat) (x₀ y : Int), AdmissibleChange σ V δ → MaximalRowRun V x₀ y L → alternatingSum L (fun a => (entryLabelSum δ (x₀ + (a : Int), y) : Int)) = 0 :=
  fun σ V δ L x₀ y hδ hrun => row_label_balance σ V δ L x₀ y hδ hrun.2.1 hrun.2.2

end TurmiteLean.Parity
