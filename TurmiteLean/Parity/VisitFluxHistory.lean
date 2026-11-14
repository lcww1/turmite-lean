import TurmiteLean.Parity.VisitFluxAxis
import TurmiteLean.Parity.BlankReturnCorners

/-!
# The finite-flux identities at the actual return times of the blank start (item 6)

Item 6 of the m6-finite-flux commission (`docs/m6_finite_flux_instruction_verbatim.md`). Prose notation: T_k =
`returnTime blank blank_blockAligned.finiteRotorSupport k`; `W blank T_k` is the actual walker state at T_k.

Each statement restates a lap-level conclusion of `VisitFlux.lean`, `VisitFluxSymbols.lean`, `VisitFluxRuns.lean`
or `VisitFluxAxis.lean` for the original blank start at the same absolute index k, by rewriting with the three
existing identities `W_returnTime_counters`, `W_returnTime_symbols` and `W_returnTime_visited`, which identify the
actual counters, symbols and visited set at T_k with `countersIter k blank zeroCounters`, `lapIter k blank` and
`visitedIter k blank emptyVisited`. Their proofs use the reviewed one-lap realisation; their only hypothesis here is
`blank_blockAligned`, and no premise of that kind appears in the new statements.

`blankVisitTotal` remains the ABSTRACT accumulated lap-visit count Σ_{m<k} `visitCount (lapIter m blank)`; it is
not identified with a walker quantity. The only relation proved here between it and the actual walk is
`return_visitTotal_emod_four_eq_departureCount`: n_k(c) and `departureCount blank 0 T_k c` agree modulo four, from
`blank_symbol_eq_increment_visitTotal` and the existing exact identity `blank_return_symbol_eq_increment`. Their
equality as natural numbers is NOT proved here.
-/

namespace TurmiteLean.Parity

/-- **Item 6**: the column identity of `column_visit_flux` with the actual counters at the return time T_k. -/
theorem return_column_visit_flux : ∀ (k L : Nat) (j y₀ : Int), alternatingSum L (fun a => (blankVisitTotal k (j, y₀ + (a : Int)) : Int)) = ((W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).counters ⟨(j, y₀), Side.south⟩ : Int) - (-1 : Int) ^ L * ((W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).counters ⟨(j, y₀ + (L : Int)), Side.south⟩ : Int) := by
  intro k L j y₀
  rw [W_returnTime_counters blank blank_blockAligned k]
  exact column_visit_flux k L j y₀

/-- **Item 6**: the row identity of `row_visit_flux` with the actual counters at the return time T_k. -/
theorem return_row_visit_flux : ∀ (k L : Nat) (x₀ y : Int), alternatingSum L (fun a => (blankVisitTotal k (x₀ + (a : Int), y) : Int)) = ((W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).counters ⟨(x₀, y), Side.west⟩ : Int) - (-1 : Int) ^ L * ((W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).counters ⟨(x₀ + (L : Int), y), Side.west⟩ : Int) := by
  intro k L x₀ y
  rw [W_returnTime_counters blank blank_blockAligned k]
  exact row_visit_flux k L x₀ y

/-- **Item 6**: the actual symbol at T_k is the abstract accumulated lap-visit count reduced modulo four. -/
theorem return_symbol_eq_increment_visitTotal : ∀ (k : Nat) (c : Cell), (W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).symbols c = increment (blankVisitTotal k c) := by
  intro k c
  rw [W_returnTime_symbols blank blank_blockAligned k]
  exact blank_symbol_eq_increment_visitTotal k c

/-- **Item 6**: the modulo-four column identity with the actual symbols and counters at T_k. -/
theorem return_column_symbol_flux_emod_four : ∀ (k L : Nat) (j y₀ : Int), alternatingSum L (fun a => (((W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).symbols (j, y₀ + (a : Int))).val : Int)) % 4 = (((W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).counters ⟨(j, y₀), Side.south⟩ : Int) - (-1 : Int) ^ L * ((W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).counters ⟨(j, y₀ + (L : Int)), Side.south⟩ : Int)) % 4 := by
  intro k L j y₀
  rw [W_returnTime_symbols blank blank_blockAligned k, W_returnTime_counters blank blank_blockAligned k]
  exact column_symbol_flux_emod_four k L j y₀

/-- **Item 6**: the modulo-four row identity with the actual symbols and counters at T_k. -/
theorem return_row_symbol_flux_emod_four : ∀ (k L : Nat) (x₀ y : Int), alternatingSum L (fun a => (((W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).symbols (x₀ + (a : Int), y)).val : Int)) % 4 = (((W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).counters ⟨(x₀, y), Side.west⟩ : Int) - (-1 : Int) ^ L * ((W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).counters ⟨(x₀ + (L : Int), y), Side.west⟩ : Int)) % 4 := by
  intro k L x₀ y
  rw [W_returnTime_symbols blank blank_blockAligned k, W_returnTime_counters blank blank_blockAligned k]
  exact row_symbol_flux_emod_four k L x₀ y

/-- **Item 6**: at a cell outside the actual visited set at T_k, every incident actual counter and every `cross`
partner is zero at T_k. -/
theorem return_unvisited_counters_zero : ∀ (k : Nat) (c : Cell), (W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).visited c = false → ∀ s : Side, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).counters ⟨c, s⟩ = 0 ∧ (W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).counters (cross ⟨c, s⟩) = 0 := by
  intro k c
  rw [W_returnTime_visited blank blank_blockAligned k, W_returnTime_counters blank blank_blockAligned k]
  exact blank_unvisited_counters_zero k c

/-- **Item 6**: every maximal run of the actual visited set at T_k in a column has alternating actual symbol sum zero
modulo four. -/
theorem return_column_run_symbol_balance : ∀ (k L : Nat) (j y₀ : Int), MaximalColumnRun (W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).visited j y₀ L → alternatingSum L (fun a => (((W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).symbols (j, y₀ + (a : Int))).val : Int)) % 4 = 0 := by
  intro k L j y₀
  rw [W_returnTime_visited blank blank_blockAligned k, W_returnTime_symbols blank blank_blockAligned k]
  exact column_run_symbol_balance k L j y₀

/-- **Item 6**: every maximal run of the actual visited set at T_k in a row has alternating actual symbol sum zero
modulo four. -/
theorem return_row_run_symbol_balance : ∀ (k L : Nat) (x₀ y : Int), MaximalRowRun (W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).visited x₀ y L → alternatingSum L (fun a => (((W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).symbols (x₀ + (a : Int), y)).val : Int)) % 4 = 0 := by
  intro k L x₀ y
  rw [W_returnTime_visited blank blank_blockAligned k, W_returnTime_symbols blank blank_blockAligned k]
  exact row_run_symbol_balance k L x₀ y

/-- **Item 6**: the axis formula with the cutoff read from the actual visited set at T_k. -/
theorem return_axis_column_visit_flux : ∀ (k L : Nat), (W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).visited ((0 : Int), (L : Int)) = false → alternatingSum L (fun a => (blankVisitTotal k ((0 : Int), (a : Int)) : Int)) = (k : Int) := by
  intro k L
  rw [W_returnTime_visited blank blank_blockAligned k]
  exact axis_column_visit_flux k L

/-- **Item 6**: the modulo-four axis formula with the actual symbols and visited set at T_k. -/
theorem return_axis_column_symbol_flux_emod_four : ∀ (k L : Nat), (W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).visited ((0 : Int), (L : Int)) = false → alternatingSum L (fun a => (((W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).symbols ((0 : Int), (a : Int))).val : Int)) % 4 = (k : Int) % 4 := by
  intro k L
  rw [W_returnTime_visited blank blank_blockAligned k, W_returnTime_symbols blank blank_blockAligned k]
  exact axis_column_symbol_flux_emod_four k L

/-- **Item 6, the modulo-four bridge**: the abstract accumulated lap-visit count n_k(c) and the actual departure
count of c on [0, T_k) agree modulo four (from `blank_symbol_eq_increment_visitTotal` and the existing exact
identity `blank_return_symbol_eq_increment`). Their equality as natural numbers is not claimed. -/
theorem return_visitTotal_emod_four_eq_departureCount : ∀ (k : Nat) (c : Cell), blankVisitTotal k c % 4 = departureCount blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) c % 4 :=
  fun k c => congrArg Fin.val ((blank_symbol_eq_increment_visitTotal k c).symm.trans (blank_return_symbol_eq_increment k c))

end TurmiteLean.Parity
