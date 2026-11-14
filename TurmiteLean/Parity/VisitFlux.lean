import TurmiteLean.Parity.Returns

/-!
# The finite-interval visit flux of the blank history (items 2, 3 and 4)

Items 2, 3 and 4 of the m6-finite-flux commission (`docs/m6_finite_flux_instruction_verbatim.md`): the local and
finite algebra. Prose notation only: σ_k = `lapIter k blank`, t_k = `countersIter k blank zeroCounters`,
n_k(c) = `blankVisitTotal k c`.

* Item 2, the definitions: `alternatingSum L f` = Σ_{a<L} (−1)^a · f a and `blankVisitTotal k c` =
  Σ_{m<k} `visitCount (lapIter m blank) c`, both finite sums over `List.range`. `alternatingSum_zero`,
  `alternatingSum_succ`, `blankVisitTotal_zero` and `blankVisitTotal_succ` are their unfolding lemmas, and
  `alternatingSum_telescope` is the telescoping identity of integer sequences (a general helper, pure algebra).
* Item 3, the local identities: for every symbol field and cell the north-plus-south and the east-plus-west Γ
  indicators equal `visitCount` (`gammaIndicator_north_add_south`, `gammaIndicator_east_add_west`, from the tile
  pairings through `gammaIndicator_mate` and the finite table of `Tile.mate`); by the counter recurrence
  `countersIter_succ'` and the zero initial counters, n_k(c) = t_k⟨c, north⟩ + t_k⟨c, south⟩ and
  n_k(c) = t_k⟨c, east⟩ + t_k⟨c, west⟩ (`blankVisitTotal_eq_north_add_south`, `blankVisitTotal_eq_east_add_west`).
  The iterated counters are cross-consistent (`blank_counters_crossConsistent`, by induction from the reviewed
  `lapCounters_crossConsistent`), which identifies the north edge of a cell with the south edge of its northern
  neighbour and its east edge with the west edge of its eastern neighbour.
* Item 4, the principal theorems `column_visit_flux` and `row_visit_flux`: for all k, L and all integer coordinates,
  Σ_{a<L} (−1)^a · n_k(j, y₀ + a) = t_k(S_0) − (−1)^L · t_k(S_L) with S_a = ⟨(j, y₀ + a), south⟩, and the row
  counterpart with west edges and increasing first coordinate. Both boundary terms are kept; k = 0 and L = 0 are
  included without a case split or a special assumption; no truncated subtraction and no exponent L − 1 occur.

The identities are stated in `Int` with explicit casts of the natural-number counters and visit counts. No
dynamical assumption enters: no balance, potential, equal labels, reflection or H1 premise — only the definitions,
the blank base, the reviewed lap recurrences and the zero initial counters. The counters are the abstract
`countersIter`; their identification with the actual walker's counters is made in `VisitFluxHistory.lean`.
-/

namespace TurmiteLean.Parity

/-- **The alternating sum** Σ_{a<L} (−1)^a · f a of an integer sequence: a finite sum over `List.range L`. -/
def alternatingSum (L : Nat) (f : Nat → Int) : Int :=
  ((List.range L).map fun a => (-1 : Int) ^ a * f a).sum

/-- **The accumulated lap-visit count** n_k(c) = Σ_{m<k} `visitCount (lapIter m blank) c` of the blank history: an
abstract lap quantity, a finite sum over `List.range k`. -/
noncomputable def blankVisitTotal (k : Nat) (c : Cell) : Nat :=
  ((List.range k).map fun m => visitCount (lapIter m blank) c).sum

/-- **Arc constancy of the Γ indicator**: a half-edge and its tile mate are on Γ(σ) together. -/
theorem gammaIndicator_mate : ∀ (σ : SymbolField) (x : Cell) (s : Side), gammaIndicator σ ⟨x, (tiling σ x).mate s⟩ = gammaIndicator σ ⟨x, s⟩ := by
  intro σ x s
  by_cases h : OnGamma σ ⟨x, s⟩
  · rw [gammaIndicator_of σ ⟨x, (tiling σ x).mate s⟩ ((onGamma_mate σ x s).mpr h), gammaIndicator_of σ ⟨x, s⟩ h]
  · rw [gammaIndicator_of_not σ ⟨x, (tiling σ x).mate s⟩ (fun h' => h ((onGamma_mate σ x s).mp h')),
      gammaIndicator_of_not σ ⟨x, s⟩ h]

/-- **The tile pairings**: the north-plus-south Γ indicators of a cell equal its east-plus-west Γ indicators,
because each tile pairs north with one of east, west and south with the other (a closed table over `Tile`). -/
theorem gammaIndicator_north_south_eq_east_west : ∀ (σ : SymbolField) (c : Cell), gammaIndicator σ ⟨c, Side.north⟩ + gammaIndicator σ ⟨c, Side.south⟩ = gammaIndicator σ ⟨c, Side.east⟩ + gammaIndicator σ ⟨c, Side.west⟩ := by
  intro σ c
  have hT : ∀ T : Tile, (T.mate Side.north = Side.east ∧ T.mate Side.south = Side.west) ∨
      (T.mate Side.north = Side.west ∧ T.mate Side.south = Side.east) := by
    intro T
    cases T <;> decide
  have hn := gammaIndicator_mate σ c Side.north
  have hs := gammaIndicator_mate σ c Side.south
  rcases hT (tiling σ c) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hn
    rw [h2] at hs
    omega
  · rw [h1] at hn
    rw [h2] at hs
    omega

/-- **Item 3, north plus south**: for every symbol field and cell, the north and south Γ indicators add up to the
visit count (at an even cell these are the two entry sides; at an odd cell by the tile pairings). -/
theorem gammaIndicator_north_add_south : ∀ (σ : SymbolField) (c : Cell), gammaIndicator σ ⟨c, Side.north⟩ + gammaIndicator σ ⟨c, Side.south⟩ = visitCount σ c := by
  intro σ c
  show _ = gammaIndicator σ ⟨c, (entryPair (oddColour c)).1⟩ + gammaIndicator σ ⟨c, (entryPair (oddColour c)).2⟩
  cases oddColour c with
  | false => rfl
  | true => exact gammaIndicator_north_south_eq_east_west σ c

/-- **Item 3, east plus west**: for every symbol field and cell, the east and west Γ indicators add up to the visit
count (at an odd cell these are the two entry sides; at an even cell by the tile pairings). -/
theorem gammaIndicator_east_add_west : ∀ (σ : SymbolField) (c : Cell), gammaIndicator σ ⟨c, Side.east⟩ + gammaIndicator σ ⟨c, Side.west⟩ = visitCount σ c := by
  intro σ c
  show _ = gammaIndicator σ ⟨c, (entryPair (oddColour c)).1⟩ + gammaIndicator σ ⟨c, (entryPair (oddColour c)).2⟩
  cases oddColour c with
  | false => exact (gammaIndicator_north_south_eq_east_west σ c).symm
  | true => rfl

/-- The empty alternating sum is zero. -/
theorem alternatingSum_zero : ∀ (f : Nat → Int), alternatingSum 0 f = 0 := fun _ => rfl

/-- One more term of the alternating sum. -/
theorem alternatingSum_succ : ∀ (L : Nat) (f : Nat → Int), alternatingSum (L + 1) f = alternatingSum L f + (-1 : Int) ^ L * f L := by
  intro L f
  show ((List.range (L + 1)).map fun a => (-1 : Int) ^ a * f a).sum =
    ((List.range L).map fun a => (-1 : Int) ^ a * f a).sum + (-1 : Int) ^ L * f L
  rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Int.add_zero]

/-- **Telescoping** (a general helper, pure algebra): if f a = g a + g (a + 1) for every a < L, then the
alternating sum of f over a < L is g 0 − (−1)^L · g L. -/
theorem alternatingSum_telescope : ∀ (L : Nat) (f g : Nat → Int), (∀ a : Nat, a < L → f a = g a + g (a + 1)) → alternatingSum L f = g 0 - (-1 : Int) ^ L * g L := by
  intro L f g
  induction L with
  | zero =>
    intro _
    rw [alternatingSum_zero, Int.pow_zero, Int.one_mul, Int.sub_self]
  | succ L ih =>
    intro h
    rw [alternatingSum_succ, ih (fun a ha => h a (by omega)), h L (by omega), Int.pow_succ, Int.mul_add,
      Int.mul_assoc, Int.neg_one_mul, Int.mul_neg]
    omega

/-- No lap before stage 0: n_0(c) = 0. -/
theorem blankVisitTotal_zero : ∀ (c : Cell), blankVisitTotal 0 c = 0 := fun _ => rfl

/-- One more lap: n_{k+1}(c) = n_k(c) + the visit count of c in the lap of σ_k. -/
theorem blankVisitTotal_succ : ∀ (k : Nat) (c : Cell), blankVisitTotal (k + 1) c = blankVisitTotal k c + visitCount (lapIter k blank) c := by
  intro k c
  show ((List.range (k + 1)).map fun m => visitCount (lapIter m blank) c).sum =
    ((List.range k).map fun m => visitCount (lapIter m blank) c).sum + visitCount (lapIter k blank) c
  rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]

/-- **Cross-consistency of the iterated counters** of the blank history, by induction on k from the zero initial
counters and the reviewed `lapCounters_crossConsistent`. -/
theorem blank_counters_crossConsistent : ∀ (k : Nat), CrossConsistent (countersIter k blank zeroCounters) := by
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    rw [countersIter_succ']
    exact lapCounters_crossConsistent (lapIter k blank) (countersIter k blank zeroCounters) ih

/-- The north edge of the cell (j, y) is the south edge of its northern neighbour (j, y + 1). -/
theorem blank_counters_north_eq_south : ∀ (k : Nat) (j y : Int), countersIter k blank zeroCounters ⟨(j, y), Side.north⟩ = countersIter k blank zeroCounters ⟨(j, y + 1), Side.south⟩ :=
  fun k j y => (blank_counters_crossConsistent k ⟨(j, y), Side.north⟩).symm

/-- The east edge of the cell (x, y) is the west edge of its eastern neighbour (x + 1, y). -/
theorem blank_counters_east_eq_west : ∀ (k : Nat) (x y : Int), countersIter k blank zeroCounters ⟨(x, y), Side.east⟩ = countersIter k blank zeroCounters ⟨(x + 1, y), Side.west⟩ :=
  fun k x y => (blank_counters_crossConsistent k ⟨(x, y), Side.east⟩).symm

/-- **Item 3**: n_k(c) = t_k⟨c, north⟩ + t_k⟨c, south⟩, by induction on k through the counter recurrence and the
zero initial counters. -/
theorem blankVisitTotal_eq_north_add_south : ∀ (k : Nat) (c : Cell), blankVisitTotal k c = countersIter k blank zeroCounters ⟨c, Side.north⟩ + countersIter k blank zeroCounters ⟨c, Side.south⟩ := by
  intro k c
  induction k with
  | zero =>
    rw [blankVisitTotal_zero]
    rfl
  | succ k ih =>
    rw [blankVisitTotal_succ, ih, countersIter_succ', ← gammaIndicator_north_add_south (lapIter k blank) c]
    show _ = (countersIter k blank zeroCounters ⟨c, Side.north⟩ + gammaIndicator (lapIter k blank) ⟨c, Side.north⟩) +
      (countersIter k blank zeroCounters ⟨c, Side.south⟩ + gammaIndicator (lapIter k blank) ⟨c, Side.south⟩)
    omega

/-- **Item 3**: n_k(c) = t_k⟨c, east⟩ + t_k⟨c, west⟩, by induction on k through the counter recurrence and the
zero initial counters. -/
theorem blankVisitTotal_eq_east_add_west : ∀ (k : Nat) (c : Cell), blankVisitTotal k c = countersIter k blank zeroCounters ⟨c, Side.east⟩ + countersIter k blank zeroCounters ⟨c, Side.west⟩ := by
  intro k c
  induction k with
  | zero =>
    rw [blankVisitTotal_zero]
    rfl
  | succ k ih =>
    rw [blankVisitTotal_succ, ih, countersIter_succ', ← gammaIndicator_east_add_west (lapIter k blank) c]
    show _ = (countersIter k blank zeroCounters ⟨c, Side.east⟩ + gammaIndicator (lapIter k blank) ⟨c, Side.east⟩) +
      (countersIter k blank zeroCounters ⟨c, Side.west⟩ + gammaIndicator (lapIter k blank) ⟨c, Side.west⟩)
    omega

/-- **Item 4, the finite-interval identity along a column**, with both boundary terms: for all k, L and integer
j, y₀, Σ_{a<L} (−1)^a · n_k(j, y₀ + a) = t_k⟨(j, y₀), south⟩ − (−1)^L · t_k⟨(j, y₀ + L), south⟩. -/
theorem column_visit_flux : ∀ (k L : Nat) (j y₀ : Int), alternatingSum L (fun a => (blankVisitTotal k (j, y₀ + (a : Int)) : Int)) = (countersIter k blank zeroCounters ⟨(j, y₀), Side.south⟩ : Int) - (-1 : Int) ^ L * (countersIter k blank zeroCounters ⟨(j, y₀ + (L : Int)), Side.south⟩ : Int) := by
  intro k L j y₀
  have h0 : y₀ + ((0 : Nat) : Int) = y₀ := Int.add_zero y₀
  have hS0 : countersIter k blank zeroCounters ⟨(j, y₀ + ((0 : Nat) : Int)), Side.south⟩ =
      countersIter k blank zeroCounters ⟨(j, y₀), Side.south⟩ := by
    rw [h0]
  rw [← hS0]
  exact alternatingSum_telescope L (fun a => (blankVisitTotal k (j, y₀ + (a : Int)) : Int))
    (fun a => (countersIter k blank zeroCounters ⟨(j, y₀ + (a : Int)), Side.south⟩ : Int))
    (fun a _ => by
      have h1 := blankVisitTotal_eq_north_add_south k (j, y₀ + (a : Int))
      have h2 := blank_counters_north_eq_south k j (y₀ + (a : Int))
      have h3 : y₀ + (a : Int) + 1 = y₀ + ((a + 1 : Nat) : Int) := by omega
      rw [h3] at h2
      show ((blankVisitTotal k (j, y₀ + (a : Int)) : Nat) : Int) =
        ((countersIter k blank zeroCounters ⟨(j, y₀ + (a : Int)), Side.south⟩ : Nat) : Int) +
          ((countersIter k blank zeroCounters ⟨(j, y₀ + ((a + 1 : Nat) : Int)), Side.south⟩ : Nat) : Int)
      omega)

/-- **Item 4, the finite-interval identity along a row**, with both boundary terms: for all k, L and integer x₀, y,
Σ_{a<L} (−1)^a · n_k(x₀ + a, y) = t_k⟨(x₀, y), west⟩ − (−1)^L · t_k⟨(x₀ + L, y), west⟩. -/
theorem row_visit_flux : ∀ (k L : Nat) (x₀ y : Int), alternatingSum L (fun a => (blankVisitTotal k (x₀ + (a : Int), y) : Int)) = (countersIter k blank zeroCounters ⟨(x₀, y), Side.west⟩ : Int) - (-1 : Int) ^ L * (countersIter k blank zeroCounters ⟨(x₀ + (L : Int), y), Side.west⟩ : Int) := by
  intro k L x₀ y
  have h0 : x₀ + ((0 : Nat) : Int) = x₀ := Int.add_zero x₀
  have hW0 : countersIter k blank zeroCounters ⟨(x₀ + ((0 : Nat) : Int), y), Side.west⟩ =
      countersIter k blank zeroCounters ⟨(x₀, y), Side.west⟩ := by
    rw [h0]
  rw [← hW0]
  exact alternatingSum_telescope L (fun a => (blankVisitTotal k (x₀ + (a : Int), y) : Int))
    (fun a => (countersIter k blank zeroCounters ⟨(x₀ + (a : Int), y), Side.west⟩ : Int))
    (fun a _ => by
      have h1 := blankVisitTotal_eq_east_add_west k (x₀ + (a : Int), y)
      have h2 := blank_counters_east_eq_west k (x₀ + (a : Int)) y
      have h3 : x₀ + (a : Int) + 1 = x₀ + ((a + 1 : Nat) : Int) := by omega
      rw [h3] at h2
      show ((blankVisitTotal k (x₀ + (a : Int), y) : Nat) : Int) =
        ((countersIter k blank zeroCounters ⟨(x₀ + (a : Int), y), Side.west⟩ : Nat) : Int) +
          ((countersIter k blank zeroCounters ⟨(x₀ + ((a + 1 : Nat) : Int), y), Side.west⟩ : Nat) : Int)
      omega)

end TurmiteLean.Parity
