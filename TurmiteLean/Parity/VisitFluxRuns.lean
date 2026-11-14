import TurmiteLean.Parity.VisitFluxSymbols
import TurmiteLean.Parity.CriterionFinite

/-!
# Unvisited boundaries, one-boundary formulas, support cutoffs and visited-run balance (items 5(b)–5(d))

Items 5(b), 5(c) and 5(d) of the m6-finite-flux commission (`docs/m6_finite_flux_instruction_verbatim.md`). Prose
notation as in `VisitFlux.lean`; V_k = `visitedIter k blank emptyVisited`.

* 5(b) `blank_unvisited_counters_zero`: if V_k(c) = false, every counter t_k⟨c, s⟩ and every `cross` partner
  t_k(cross ⟨c, s⟩) is zero. It is derived from the reviewed visitedness recurrence (`visitedIter_succ'` with
  `lapVisited`: a cell unvisited at stage k had visit count 0 in every earlier lap, so n_k(c) = 0 —
  `blank_unvisited_visitTotal_zero`), the local identities of `VisitFlux.lean` and the cross-consistency of the
  iterated counters; it is not assumed as a new invariant.
* 5(c) the one-boundary formulas `column_visit_flux_of_top_zero`, `row_visit_flux_of_right_zero` (the far boundary
  counter is zero) and their unvisited-boundary versions `column_visit_flux_of_top_unvisited`,
  `row_visit_flux_of_right_unvisited`. Kept separate from these finite identities, the existential support facts
  `column_unvisited_cutoff_exists`, `row_unvisited_cutoff_exists`: for each k and each half-column (half-row) some
  cutoff exists beyond which every cell is unvisited, derived from the reviewed finiteness `exists_visited_list`
  through the list bound `exists_int_bound_on_list` (a general helper). They are existence statements only: no
  bound is computed, nothing is uniform in k, and no cutoff function is defined.
* 5(d) visited-run balance: the helpers `column_interval_visit_balance`, `row_interval_visit_balance` (the exact
  integer balance of the accumulated visits over an interval bounded by unvisited cells, from the two zero boundary
  counters, not from whole-column or whole-row balance) and the commissioned `column_interval_symbol_balance`,
  `row_interval_symbol_balance` (the alternating symbol sum is zero modulo four). `MaximalColumnRun` and
  `MaximalRowRun` describe a maximal visited run; `column_run_symbol_balance` and `row_run_symbol_balance` hold for
  every such run of every column (row), with no assumption that a column or row has only one run. Their proofs use
  only the two unvisited boundary cells; the component "every cell of the run is visited" is not used.
-/

namespace TurmiteLean.Parity

/-- An unvisited cell of the blank history has accumulated lap-visit count zero (the reviewed visitedness
recurrence `visitedIter_succ'`). -/
theorem blank_unvisited_visitTotal_zero : ∀ (k : Nat) (c : Cell), visitedIter k blank emptyVisited c = false → blankVisitTotal k c = 0 := by
  intro k c
  induction k with
  | zero =>
    intro _
    exact blankVisitTotal_zero c
  | succ k ih =>
    intro h
    rw [visitedIter_succ'] at h
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
    have hv := of_decide_eq_false h2
    rw [blankVisitTotal_succ, ih h1]
    omega

/-- **Item 5(b)**: at a cell unvisited at stage k, every incident counter and every `cross` partner is zero. -/
theorem blank_unvisited_counters_zero : ∀ (k : Nat) (c : Cell), visitedIter k blank emptyVisited c = false → ∀ s : Side, countersIter k blank zeroCounters ⟨c, s⟩ = 0 ∧ countersIter k blank zeroCounters (cross ⟨c, s⟩) = 0 := by
  intro k c h s
  have h0 := blank_unvisited_visitTotal_zero k c h
  have hNS := blankVisitTotal_eq_north_add_south k c
  have hEW := blankVisitTotal_eq_east_add_west k c
  have hself : countersIter k blank zeroCounters ⟨c, s⟩ = 0 := by
    cases s <;> omega
  exact ⟨hself, (blank_counters_crossConsistent k ⟨c, s⟩).trans hself⟩

/-- **Item 5(c)**: the one-boundary column formula when the upper boundary counter is zero. -/
theorem column_visit_flux_of_top_zero : ∀ (k L : Nat) (j y₀ : Int), countersIter k blank zeroCounters ⟨(j, y₀ + (L : Int)), Side.south⟩ = 0 → alternatingSum L (fun a => (blankVisitTotal k (j, y₀ + (a : Int)) : Int)) = (countersIter k blank zeroCounters ⟨(j, y₀), Side.south⟩ : Int) := by
  intro k L j y₀ h
  have hv := column_visit_flux k L j y₀
  rw [h] at hv
  omega

/-- **Item 5(c)**: the one-boundary row formula when the right boundary counter is zero. -/
theorem row_visit_flux_of_right_zero : ∀ (k L : Nat) (x₀ y : Int), countersIter k blank zeroCounters ⟨(x₀ + (L : Int), y), Side.west⟩ = 0 → alternatingSum L (fun a => (blankVisitTotal k (x₀ + (a : Int), y) : Int)) = (countersIter k blank zeroCounters ⟨(x₀, y), Side.west⟩ : Int) := by
  intro k L x₀ y h
  have hv := row_visit_flux k L x₀ y
  rw [h] at hv
  omega

/-- **Item 5(c)**: the one-boundary column formula when the cell (j, y₀ + L) is unvisited at stage k. -/
theorem column_visit_flux_of_top_unvisited : ∀ (k L : Nat) (j y₀ : Int), visitedIter k blank emptyVisited (j, y₀ + (L : Int)) = false → alternatingSum L (fun a => (blankVisitTotal k (j, y₀ + (a : Int)) : Int)) = (countersIter k blank zeroCounters ⟨(j, y₀), Side.south⟩ : Int) :=
  fun k L j y₀ h =>
    column_visit_flux_of_top_zero k L j y₀ (blank_unvisited_counters_zero k (j, y₀ + (L : Int)) h Side.south).1

/-- **Item 5(c)**: the one-boundary row formula when the cell (x₀ + L, y) is unvisited at stage k. -/
theorem row_visit_flux_of_right_unvisited : ∀ (k L : Nat) (x₀ y : Int), visitedIter k blank emptyVisited (x₀ + (L : Int), y) = false → alternatingSum L (fun a => (blankVisitTotal k (x₀ + (a : Int), y) : Int)) = (countersIter k blank zeroCounters ⟨(x₀, y), Side.west⟩ : Int) :=
  fun k L x₀ y h =>
    row_visit_flux_of_right_zero k L x₀ y (blank_unvisited_counters_zero k (x₀ + (L : Int), y) h Side.west).1

/-- A list fact (a general helper): an integer function is bounded above on the members of a finite list. -/
theorem exists_int_bound_on_list : ∀ (L : List Cell) (f : Cell → Int), ∃ B : Nat, ∀ c : Cell, c ∈ L → f c < (B : Int) := by
  intro L f
  induction L with
  | nil => exact ⟨0, fun _ hc => absurd hc List.not_mem_nil⟩
  | cons x L ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B ((f x).toNat + 1), fun c hc => ?_⟩
    have hmax1 := Nat.le_max_left B ((f x).toNat + 1)
    have hmax2 := Nat.le_max_right B ((f x).toNat + 1)
    rcases List.mem_cons.mp hc with hcx | hcL
    · rw [hcx]
      have hx := Int.self_le_toNat (f x)
      omega
    · have hc' := hB c hcL
      omega

/-- **Item 5(c), the support fact along a column** (an existence statement only, separate from the finite
identity): for each k and each half-column some cutoff exists beyond which every cell is unvisited at stage k. -/
theorem column_unvisited_cutoff_exists : ∀ (k : Nat) (j y₀ : Int), ∃ L₀ : Nat, ∀ L : Nat, L₀ ≤ L → visitedIter k blank emptyVisited (j, y₀ + (L : Int)) = false := by
  intro k j y₀
  obtain ⟨Ls, hLs⟩ := exists_visited_list k
  obtain ⟨B, hB⟩ := exists_int_bound_on_list Ls (fun c => c.2 - y₀)
  refine ⟨B, fun L hL => ?_⟩
  cases h : visitedIter k blank emptyVisited (j, y₀ + (L : Int)) with
  | false => rfl
  | true =>
    have hlt : y₀ + (L : Int) - y₀ < (B : Int) := hB (j, y₀ + (L : Int)) ((hLs (j, y₀ + (L : Int))).mp h)
    exact absurd hlt (by omega)

/-- **Item 5(c), the support fact along a row** (an existence statement only, separate from the finite identity):
for each k and each half-row some cutoff exists beyond which every cell is unvisited at stage k. -/
theorem row_unvisited_cutoff_exists : ∀ (k : Nat) (x₀ y : Int), ∃ L₀ : Nat, ∀ L : Nat, L₀ ≤ L → visitedIter k blank emptyVisited (x₀ + (L : Int), y) = false := by
  intro k x₀ y
  obtain ⟨Ls, hLs⟩ := exists_visited_list k
  obtain ⟨B, hB⟩ := exists_int_bound_on_list Ls (fun c => c.1 - x₀)
  refine ⟨B, fun L hL => ?_⟩
  cases h : visitedIter k blank emptyVisited (x₀ + (L : Int), y) with
  | false => rfl
  | true =>
    have hlt : x₀ + (L : Int) - x₀ < (B : Int) := hB (x₀ + (L : Int), y) ((hLs (x₀ + (L : Int), y)).mp h)
    exact absurd hlt (by omega)

/-- **Exact balance of the accumulated visits along a column interval** bounded by unvisited cells (a helper for
item 5(d)): both zero boundary counters are used — the north counter of the lower cell (j, y₀ − 1), which is the
south counter of (j, y₀), and the south counter of the upper cell (j, y₀ + L). -/
theorem column_interval_visit_balance : ∀ (k L : Nat) (j y₀ : Int), visitedIter k blank emptyVisited (j, y₀ - 1) = false → visitedIter k blank emptyVisited (j, y₀ + (L : Int)) = false → alternatingSum L (fun a => (blankVisitTotal k (j, y₀ + (a : Int)) : Int)) = 0 := by
  intro k L j y₀ hlow hup
  have hb := (blank_unvisited_counters_zero k (j, y₀ - 1) hlow Side.north).1
  have hc := blank_counters_north_eq_south k j (y₀ - 1)
  have he : y₀ - 1 + 1 = y₀ := by omega
  rw [he] at hc
  have key := column_visit_flux_of_top_unvisited k L j y₀ hup
  omega

/-- **Exact balance of the accumulated visits along a row interval** bounded by unvisited cells (a helper for item
5(d)): both zero boundary counters are used — the east counter of the left cell (x₀ − 1, y), which is the west
counter of (x₀, y), and the west counter of the right cell (x₀ + L, y). -/
theorem row_interval_visit_balance : ∀ (k L : Nat) (x₀ y : Int), visitedIter k blank emptyVisited (x₀ - 1, y) = false → visitedIter k blank emptyVisited (x₀ + (L : Int), y) = false → alternatingSum L (fun a => (blankVisitTotal k (x₀ + (a : Int), y) : Int)) = 0 := by
  intro k L x₀ y hlow hup
  have hb := (blank_unvisited_counters_zero k (x₀ - 1, y) hlow Side.east).1
  have hc := blank_counters_east_eq_west k (x₀ - 1) y
  have he : x₀ - 1 + 1 = x₀ := by omega
  rw [he] at hc
  have key := row_visit_flux_of_right_unvisited k L x₀ y hup
  omega

/-- **Item 5(d), along a column**: for a finite column interval bounded by unvisited cells on both ends, the
alternating symbol sum is zero modulo four. -/
theorem column_interval_symbol_balance : ∀ (k L : Nat) (j y₀ : Int), visitedIter k blank emptyVisited (j, y₀ - 1) = false → visitedIter k blank emptyVisited (j, y₀ + (L : Int)) = false → alternatingSum L (fun a => ((lapIter k blank (j, y₀ + (a : Int))).val : Int)) % 4 = 0 := by
  intro k L j y₀ hlow hup
  have hcongr := alternatingSum_emod_four_congr L (fun a => ((lapIter k blank (j, y₀ + (a : Int))).val : Int))
    (fun a => (blankVisitTotal k (j, y₀ + (a : Int)) : Int)) (fun a _ => by
      show ((lapIter k blank (j, y₀ + (a : Int))).val : Int) % 4 =
        ((blankVisitTotal k (j, y₀ + (a : Int)) : Nat) : Int) % 4
      rw [blank_symbol_val_eq_visitTotal_mod_four]
      omega)
  have hbal := column_interval_visit_balance k L j y₀ hlow hup
  omega

/-- **Item 5(d), along a row**: for a finite row interval bounded by unvisited cells on both ends, the alternating
symbol sum is zero modulo four. -/
theorem row_interval_symbol_balance : ∀ (k L : Nat) (x₀ y : Int), visitedIter k blank emptyVisited (x₀ - 1, y) = false → visitedIter k blank emptyVisited (x₀ + (L : Int), y) = false → alternatingSum L (fun a => ((lapIter k blank (x₀ + (a : Int), y)).val : Int)) % 4 = 0 := by
  intro k L x₀ y hlow hup
  have hcongr := alternatingSum_emod_four_congr L (fun a => ((lapIter k blank (x₀ + (a : Int), y)).val : Int))
    (fun a => (blankVisitTotal k (x₀ + (a : Int), y) : Int)) (fun a _ => by
      show ((lapIter k blank (x₀ + (a : Int), y)).val : Int) % 4 =
        ((blankVisitTotal k (x₀ + (a : Int), y) : Nat) : Int) % 4
      rw [blank_symbol_val_eq_visitTotal_mod_four]
      omega)
  have hbal := row_interval_visit_balance k L x₀ y hlow hup
  omega

/-- **A maximal visited run of a column**: the L cells (j, y₀), …, (j, y₀ + L − 1) are in D and the two cells
bounding them, (j, y₀ − 1) and (j, y₀ + L), are not. -/
def MaximalColumnRun (D : Cell → Bool) (j y₀ : Int) (L : Nat) : Prop :=
  (∀ a : Nat, a < L → D (j, y₀ + (a : Int)) = true) ∧ D (j, y₀ - 1) = false ∧ D (j, y₀ + (L : Int)) = false

/-- **A maximal visited run of a row**: the L cells (x₀, y), …, (x₀ + L − 1, y) are in D and the two cells
bounding them, (x₀ − 1, y) and (x₀ + L, y), are not. -/
def MaximalRowRun (D : Cell → Bool) (x₀ y : Int) (L : Nat) : Prop :=
  (∀ a : Nat, a < L → D (x₀ + (a : Int), y) = true) ∧ D (x₀ - 1, y) = false ∧ D (x₀ + (L : Int), y) = false

/-- **Item 5(d), restated for every maximal visited run of every column** (no column is assumed to have only one
run). The proof uses only the two unvisited boundary cells of the run. -/
theorem column_run_symbol_balance : ∀ (k L : Nat) (j y₀ : Int), MaximalColumnRun (visitedIter k blank emptyVisited) j y₀ L → alternatingSum L (fun a => ((lapIter k blank (j, y₀ + (a : Int))).val : Int)) % 4 = 0 :=
  fun k L j y₀ h => column_interval_symbol_balance k L j y₀ h.2.1 h.2.2

/-- **Item 5(d), restated for every maximal visited run of every row** (no row is assumed to have only one run).
The proof uses only the two unvisited boundary cells of the run. -/
theorem row_run_symbol_balance : ∀ (k L : Nat) (x₀ y : Int), MaximalRowRun (visitedIter k blank emptyVisited) x₀ y L → alternatingSum L (fun a => ((lapIter k blank (x₀ + (a : Int), y)).val : Int)) % 4 = 0 :=
  fun k L x₀ y h => row_interval_symbol_balance k L x₀ y h.2.1 h.2.2

end TurmiteLean.Parity
