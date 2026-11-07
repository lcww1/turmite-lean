import TurmiteLean.Parity.Lookups

/-!
# The visited set of the actual walk: foundations

Semantic facts about the visited set of the actual execution `W σ₀ n` (`Returns.lean`), derived from the genuine
`step` of `Walker.lean`. The convention is the reviewed one: a step taken at a cell marks the cell being LEFT as
visited (`W_succ_visited`); arriving at a cell does not mark it (`arrival_not_marked`).

* `unvisited_symbols_start` (L1 of Appendix C of the finite-reduction audit): an unvisited cell keeps its start
  symbol.
* `visited_mono` (L3), with the one-step, `≤` and contrapositive forms: visitedness is monotone.
* `visited_iff_mem_occupied`, `visited_finite`: at each finite time the visited set is the member set of an explicit
  list, the cells occupied before that time (the empty list at time 0).
* `visited_closure` (L2): the visited set lies in every set that contains the origin and is closed under visited
  4-neighbours; the proof follows the walk's actual path (`W_succ_cell`: consecutive cells are neighbours).
* `origin_visited`, `origin_visited_returnTime`: the origin is visited at every positive time and at every positive
  return.
* `visitedLookup_closure` (L2b) and its block-aligned form: through the reviewed `visitedLookup_correct_arcs`, the
  same closure for the cells on which the visitedness lookup answers true.

These are semantic theorems. L2b is a closure statement about the lookup function as a mathematical object: no list
of cells is supplied to any procedure, and no exploration is formalised here.
-/

namespace TurmiteLean.Parity

/-- The actual execution at time zero is the initial state. -/
theorem W_zero (σ₀ : SymbolField) : W σ₀ 0 = initial σ₀ emptyVisited zeroCounters := rfl

/-- One more step of the actual execution is one genuine `step`. -/
theorem W_succ (σ₀ : SymbolField) (n : Nat) : W σ₀ (n + 1) = step (W σ₀ n) := rfl

/-- Execution composition for the actual execution: the state at `n + m` is `m` steps from the state at `n`. -/
theorem W_add (σ₀ : SymbolField) (n m : Nat) : W σ₀ (n + m) = run m (W σ₀ n) :=
  run_add n m (initial σ₀ emptyVisited zeroCounters)

/-- Time zero: head at the origin heading north, nothing visited, the start symbols, zero counters. -/
theorem W_zero_fields (σ₀ : SymbolField) :
    (W σ₀ 0).cell = (0, 0) ∧ (W σ₀ 0).heading = .north ∧ (W σ₀ 0).visited = emptyVisited ∧
      (W σ₀ 0).symbols = σ₀ ∧ (W σ₀ 0).counters = zeroCounters :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Consecutive cells of the walk are 4-neighbours: the move goes through the exit side. -/
theorem W_succ_cell (σ₀ : SymbolField) (n : Nat) :
    (W σ₀ (n + 1)).cell = neighbour (W σ₀ n).cell (exitSide (W σ₀ n)) := rfl

/-- The visitedness convention of the genuine step: the cell being LEFT becomes visited. -/
theorem W_succ_visited (σ₀ : SymbolField) (n : Nat) (x : Cell) :
    (W σ₀ (n + 1)).visited x = true ↔ (W σ₀ n).visited x = true ∨ x = (W σ₀ n).cell := by
  show ((W σ₀ n).visited x || decide (x = (W σ₀ n).cell)) = true ↔ _
  rw [Bool.or_eq_true, decide_eq_true_iff]

/-- A neighbour is a different cell. -/
theorem neighbour_ne (c : Cell) (s : Side) : neighbour c s ≠ c := by
  obtain ⟨a, b⟩ := c
  cases s
  · intro h
    have h2 : b + 1 = b := congrArg Prod.snd h
    omega
  · intro h
    have h1 : a + 1 = a := congrArg Prod.fst h
    omega
  · intro h
    have h2 : b - 1 = b := congrArg Prod.snd h
    omega
  · intro h
    have h1 : a - 1 = a := congrArg Prod.fst h
    omega

/-- Arriving does not mark: the flag of the arrival cell after a step is its flag before the step. -/
theorem arrival_not_marked (σ₀ : SymbolField) (n : Nat) :
    (W σ₀ (n + 1)).visited (W σ₀ (n + 1)).cell = (W σ₀ n).visited (W σ₀ (n + 1)).cell := by
  have hne : ¬ (W σ₀ (n + 1)).cell = (W σ₀ n).cell := neighbour_ne _ _
  show ((W σ₀ n).visited (W σ₀ (n + 1)).cell || decide ((W σ₀ (n + 1)).cell = (W σ₀ n).cell)) =
    (W σ₀ n).visited (W σ₀ (n + 1)).cell
  rw [decide_eq_false hne, Bool.or_false]

/-- **L1 (Appendix C).** An unvisited cell keeps its start symbol. -/
theorem unvisited_symbols_start :
    ∀ (σ₀ : SymbolField) (n : Nat) (x : Cell), (W σ₀ n).visited x = false → (W σ₀ n).symbols x = σ₀ x := by
  intro σ₀ n x
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have hv : ((W σ₀ n).visited x || decide (x = (W σ₀ n).cell)) = false := h
    rw [Bool.or_eq_false_iff] at hv
    have hne : ¬ x = (W σ₀ n).cell := of_decide_eq_false hv.2
    show (if x = (W σ₀ n).cell then (W σ₀ n).symbols x + 1 else (W σ₀ n).symbols x) = σ₀ x
    rw [ite_eq_right hne]
    exact ih hv.1

/-- Monotonicity, one step. -/
theorem visited_mono_step (σ₀ : SymbolField) (n : Nat) (x : Cell) (h : (W σ₀ n).visited x = true) :
    (W σ₀ (n + 1)).visited x = true :=
  (W_succ_visited σ₀ n x).mpr (Or.inl h)

/-- **L3 (Appendix C).** Visitedness is monotone. -/
theorem visited_mono :
    ∀ (σ₀ : SymbolField) (n m : Nat) (x : Cell), (W σ₀ n).visited x = true → (W σ₀ (n + m)).visited x = true := by
  intro σ₀ n m x h
  induction m with
  | zero => exact h
  | succ m ih => exact visited_mono_step σ₀ (n + m) x ih

/-- Monotonicity, `≤` form. -/
theorem visited_mono_le (σ₀ : SymbolField) {n n' : Nat} (hle : n ≤ n') (x : Cell)
    (h : (W σ₀ n).visited x = true) : (W σ₀ n').visited x = true := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact visited_mono σ₀ n m x h

/-- Monotonicity, contrapositive: a cell unvisited at `n'` is unvisited at every `n ≤ n'`. -/
theorem unvisited_of_le (σ₀ : SymbolField) {n n' : Nat} (hle : n ≤ n') (x : Cell)
    (h : (W σ₀ n').visited x = false) : (W σ₀ n).visited x = false := by
  cases hv : (W σ₀ n).visited x with
  | false => rfl
  | true =>
    rw [visited_mono_le σ₀ hle x hv] at h
    exact absurd h (by decide)

/-- The cell occupied at time `k` is visited at every later time. -/
theorem occupied_visited (σ₀ : SymbolField) {k n : Nat} (hk : k < n) :
    (W σ₀ n).visited (W σ₀ k).cell = true :=
  (W_visited_iff σ₀ n _).mpr ⟨k, hk, rfl⟩

/-- **Finite presentation (explicit).** The visited set at time `n` is presented by the list of the cells occupied
before `n`. -/
theorem visited_iff_mem_occupied (σ₀ : SymbolField) (n : Nat) (x : Cell) :
    (W σ₀ n).visited x = true ↔ x ∈ (List.range n).map (fun k => (W σ₀ k).cell) := by
  rw [W_visited_iff, List.mem_map]
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ⟨k, List.mem_range.mpr hk, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨k, List.mem_range.mp hk, hx⟩

/-- **Finite presentation.** At each finite time the visited set is the member set of a list of length `n`
(empty at time 0). -/
theorem visited_finite (σ₀ : SymbolField) (n : Nat) :
    ∃ L : List Cell, L.length = n ∧ ∀ x : Cell, (W σ₀ n).visited x = true ↔ x ∈ L :=
  ⟨(List.range n).map (fun k => (W σ₀ k).cell), by rw [List.length_map, List.length_range],
    visited_iff_mem_occupied σ₀ n⟩

/-- **L2 (Appendix C).** The visited set lies in every set that contains the origin and is closed under visited
4-neighbours; the proof follows the walk's actual path. -/
theorem visited_closure :
    ∀ (σ₀ : SymbolField) (n : Nat) (E : Cell → Prop), E (0, 0) →
      (∀ (x : Cell) (s : Side), E x → (W σ₀ n).visited (neighbour x s) = true → E (neighbour x s)) →
      ∀ x : Cell, (W σ₀ n).visited x = true → E x := by
  intro σ₀ n E h0 hcl x hx
  have path : ∀ k, k < n → E (W σ₀ k).cell := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hv : (W σ₀ n).visited (neighbour (W σ₀ k).cell (exitSide (W σ₀ k))) = true := by
        rw [← W_succ_cell]
        exact occupied_visited σ₀ hk
      rw [W_succ_cell]
      exact hcl _ _ (ih (Nat.lt_of_succ_lt hk)) hv
  obtain ⟨k, hk, rfl⟩ := (W_visited_iff σ₀ n x).mp hx
  exact path k hk

/-- The origin is visited at every positive time. -/
theorem origin_visited (σ₀ : SymbolField) {n : Nat} (hn : 0 < n) : (W σ₀ n).visited (0, 0) = true :=
  occupied_visited σ₀ hn

/-- The origin is visited at every positive return. -/
theorem origin_visited_returnTime (σ₀ : SymbolField) (hs : FiniteRotorSupport σ₀) {i : Nat} (hi : 1 ≤ i) :
    (W σ₀ (returnTime σ₀ hs i)).visited (0, 0) = true :=
  origin_visited σ₀ (Nat.lt_of_lt_of_le hi (returnTime_ge σ₀ hs i))

/-- L2b for a block-aligned start: for a realising return and a correct visitedness oracle, a set E that contains the
origin, consists of cells on which the lookup answers true, and is closed under neighbours on which it answers true,
is exactly the set of cells on which the lookup answers true. A semantic statement about the lookup function, through
`visitedLookup_correct_arcs` and `visited_closure`; it supplies no list to any procedure. -/
theorem visitedLookup_closure_of (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (E : Cell → Prop) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (h0 : E (0, 0))
    (hsub : ∀ x : Cell, E x → visitedLookup R.erase ov x = true)
    (hcl : ∀ (x : Cell) (s : Side), E x → visitedLookup R.erase ov (neighbour x s) = true → E (neighbour x s)) :
    ∀ x : Cell, visitedLookup R.erase ov x = true ↔ E x := by
  have hlk : ∀ u : Cell,
      visitedLookup R.erase ov u = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u :=
    visitedLookup_correct_arcs σ₀ hb i R hR ov hov
  intro x
  constructor
  · intro hx
    rw [hlk] at hx
    exact visited_closure σ₀ _ E h0 (fun y s hy hv => hcl y s hy (by rw [hlk]; exact hv)) x hx
  · exact hsub x

/-- **L2b (Appendix C).** The blank form of `visitedLookup_closure_of`: a semantic closure statement about the
lookup function; it supplies no list to any procedure. -/
theorem visitedLookup_closure :
    ∀ (i : Nat) (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (E : Cell → Prop),
      RealisesArcs R blank i → VisOracleCorrect blank blank_blockAligned i R.erase ov → E (0, 0) →
      (∀ x : Cell, E x → visitedLookup R.erase ov x = true) →
      (∀ (x : Cell) (s : Side), E x → visitedLookup R.erase ov (neighbour x s) = true → E (neighbour x s)) →
      ∀ x : Cell, visitedLookup R.erase ov x = true ↔ E x :=
  fun i R ov E hR hov h0 hsub hcl => visitedLookup_closure_of blank blank_blockAligned i R ov E hR hov h0 hsub hcl

end TurmiteLean.Parity
