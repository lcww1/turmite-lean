import TurmiteLean.Parity.Node7Pipeline

/-!
# Node (8): finite recovery of F_{i+3} and the canonical singly passed exchange sites

A pure transformation of captured data: the captured Γ_{i+3} replay `r : ReplayResult` and a parity function
`par : Cell → Option Parity` (the parity carried by a processed node-(7) result). No actual history, σ₀,
return index, semantic tiling, target exchange set or correctness certificate is an input; no oracle, parity
request, tracing or schedule construction occurs.

* `exchangeDecision r par x : Option Bool` — the registered exchange rule with curve membership explicit:
  a cell passed twice by the replay is exchanged (no parity lookup); a cell passed once is exchanged iff its
  parity is 1, and stays UNRESOLVED (`none`) while its parity is missing — `none` is never read as even, false
  or "not exchanged"; a cell the replay does not pass is not exchanged; an unsupported count (three or more
  passes, impossible for genuine curve data) is a malformed input and stays `none` explicitly.
* finite data on the duplicate-free cells of the replay (`replayCells`): `exchangeCells` (the resolved-exchanged
  cells, F_{i+3} when complete), `unresolvedCells` (the singly passed cells with no parity, and any malformed
  count) and `malformedCells` (the unsupported counts, listed separately so that a missing parity and a
  malformed count are never confused), with membership, provenance and duplicate-freedom
  (`mem_exchangeCells_iff`, `mem_unresolvedCells_iff`, `mem_malformedCells_iff`, `mem_unresolvedCells_cases`,
  `exchangeCells_nodup`, `unresolvedCells_nodup`, `malformedCells_nodup`, `exchangeCells_subset`).
* `readiness8 r par : Bool` — the finite check that every cell of the replay has at most two passes and every
  singly passed cell has a parity value; when it holds every cell's decision is resolved and the unresolved and
  malformed data are empty (`readiness8_iff`, `readiness8_decided`, `readiness8_unresolved_nil`,
  `readiness8_malformed_nil`). Processing a node-(7) result and having
  complete parity data are distinguished by this check (`Node8Exchange` never infers completeness from a
  constructor).
* `canonicalSites r par : List (Cell × Side)` — for each singly passed exchanged cell, the other arc's
  deterministic entry representative from its recorded Γ_{i+3} role entry (`otherEntry` of the replayed state's
  side): exact membership and provenance (`mem_canonicalSites`), one site per cell and no duplicates
  (`canonicalSites_cells_pairwise`, `canonicalSites_cells_nodup`, `canonicalSites_nodup`,
  `canonicalSites_unique_cell`), entry orientation (`canonicalSites_entry`), no doubly passed cell
  (`canonicalSites_count_one`), every site cell exchanged (`canonicalSites_exchanged`). These are T_{i+3} arcs,
  selected from the captured tiles BEFORE lap i+3 — nothing is switched by F_{i+3}.

The actual-history correspondence of these data for the consumed node-(7) result is in `Node8Pipeline.lean`.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The cells of the captured replay -/

/-- The duplicate-free cells of a captured replay. -/
def replayCells (r : ReplayResult) : List Cell := dedup ((replayStates r).map (fun s => s.cell))

theorem mem_replayCells (r : ReplayResult) (x : Cell) : x ∈ replayCells r ↔ ∃ s ∈ replayStates r, s.cell = x := by
  unfold replayCells
  rw [mem_dedup, List.mem_map]

theorem replayCells_nodup (r : ReplayResult) : (replayCells r).Nodup := dedup_nodup _

/-- A cell is in the replay iff the replay passes it. -/
theorem mem_replayCells_iff_count (r : ReplayResult) (x : Cell) : x ∈ replayCells r ↔ 0 < passCount3 r x := by
  rw [mem_replayCells, passCount3_eq_states]
  unfold passCountOf
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨s, hs, hsx⟩
    exact ⟨s, hs, decide_eq_true_iff.mpr hsx⟩
  · rintro ⟨s, hs, hsx⟩
    exact ⟨s, hs, decide_eq_true_iff.mp hsx⟩

/-! ## The exchange decision -/

/-- The registered exchange rule: passed twice ⇒ exchanged; passed once ⇒ iff parity 1, unresolved while the
parity is missing; not passed ⇒ not exchanged; any other count ⇒ malformed (unresolved). -/
def exchangeDecision (r : ReplayResult) (par : Cell → Option Parity) (x : Cell) : Option Bool :=
  if passCount3 r x = 2 then some true
  else if passCount3 r x = 1 then (par x).map (fun p => decide (p = 1))
  else if passCount3 r x = 0 then some false
  else none

section Decision
variable (r : ReplayResult) (par : Cell → Option Parity)

theorem exchangeDecision_two (x : Cell) (h : passCount3 r x = 2) : exchangeDecision r par x = some true := by
  have h' : (passCount3 r x = 2) = True := eq_true h
  simp only [exchangeDecision, h', ↓reduceIte]

theorem exchangeDecision_one (x : Cell) (h : passCount3 r x = 1) :
    exchangeDecision r par x = (par x).map (fun p => decide (p = 1)) := by
  have h2 : (passCount3 r x = 2) = False := eq_false (by omega)
  have h1 : (passCount3 r x = 1) = True := eq_true h
  simp only [exchangeDecision, h2, h1, ↓reduceIte]

theorem exchangeDecision_zero (x : Cell) (h : passCount3 r x = 0) : exchangeDecision r par x = some false := by
  have h2 : (passCount3 r x = 2) = False := eq_false (by omega)
  have h1 : (passCount3 r x = 1) = False := eq_false (by omega)
  have h0 : (passCount3 r x = 0) = True := eq_true h
  simp only [exchangeDecision, h2, h1, h0, ↓reduceIte]

/-- An unsupported count is an explicit malformed-input branch. -/
theorem exchangeDecision_malformed (x : Cell) (h : 2 < passCount3 r x) : exchangeDecision r par x = none := by
  have h2 : (passCount3 r x = 2) = False := eq_false (by omega)
  have h1 : (passCount3 r x = 1) = False := eq_false (by omega)
  have h0 : (passCount3 r x = 0) = False := eq_false (by omega)
  simp only [exchangeDecision, h2, h1, h0, ↓reduceIte]

/-- **Resolved as exchanged** iff passed twice, or passed once with parity 1. -/
theorem exchangeDecision_true_iff (x : Cell) :
    exchangeDecision r par x = some true ↔ (passCount3 r x = 2 ∨ (passCount3 r x = 1 ∧ par x = some 1)) := by
  by_cases h2 : passCount3 r x = 2
  · rw [exchangeDecision_two r par x h2]
    exact ⟨fun _ => Or.inl h2, fun _ => rfl⟩
  · by_cases h1 : passCount3 r x = 1
    · rw [exchangeDecision_one r par x h1]
      constructor
      · intro h
        cases hp : par x with
        | none =>
          rw [hp, Option.map_none] at h
          cases h
        | some p =>
          rw [hp, Option.map_some] at h
          have hd : decide (p = 1) = true := Option.some.inj h
          right
          refine ⟨h1, ?_⟩
          rw [decide_eq_true_iff.mp hd]
      · rintro (h | ⟨_, hp⟩)
        · exact absurd h h2
        · rw [hp, Option.map_some]
          decide
    · by_cases h0 : passCount3 r x = 0
      · rw [exchangeDecision_zero r par x h0]
        constructor
        · intro h
          cases h
        · rintro (h | ⟨h, _⟩) <;> omega
      · rw [exchangeDecision_malformed r par x (by omega)]
        constructor
        · intro h
          cases h
        · rintro (h | ⟨h, _⟩)
          · exact absurd h h2
          · exact absurd h h1

/-- **Resolved as not exchanged** iff not passed, or passed once with a parity other than 1. -/
theorem exchangeDecision_false_iff (x : Cell) :
    exchangeDecision r par x = some false ↔
      (passCount3 r x = 0 ∨ (passCount3 r x = 1 ∧ ∃ p, par x = some p ∧ p ≠ 1)) := by
  by_cases h2 : passCount3 r x = 2
  · rw [exchangeDecision_two r par x h2]
    constructor
    · intro h
      cases h
    · rintro (h | ⟨h, _⟩) <;> omega
  · by_cases h1 : passCount3 r x = 1
    · rw [exchangeDecision_one r par x h1]
      constructor
      · intro h
        cases hp : par x with
        | none =>
          rw [hp, Option.map_none] at h
          cases h
        | some p =>
          rw [hp, Option.map_some] at h
          have hd : decide (p = 1) = false := Option.some.inj h
          right
          exact ⟨h1, p, rfl, fun hp1 => by rw [decide_eq_true_iff.mpr hp1] at hd; cases hd⟩
      · rintro (h | ⟨_, p, hp, hp1⟩)
        · omega
        · rw [hp, Option.map_some]
          have hd : decide (p = 1) = false := by
            cases hd : decide (p = 1)
            · rfl
            · exact absurd (decide_eq_true_iff.mp hd) hp1
          rw [hd]
    · by_cases h0 : passCount3 r x = 0
      · rw [exchangeDecision_zero r par x h0]
        exact ⟨fun _ => Or.inl h0, fun _ => rfl⟩
      · rw [exchangeDecision_malformed r par x (by omega)]
        constructor
        · intro h
          cases h
        · rintro (h | ⟨h, _⟩)
          · exact absurd h h0
          · exact absurd h h1

/-- **Unresolved** iff passed once with a missing parity, or a malformed count. -/
theorem exchangeDecision_none_iff (x : Cell) :
    exchangeDecision r par x = none ↔ ((passCount3 r x = 1 ∧ par x = none) ∨ 2 < passCount3 r x) := by
  by_cases h2 : passCount3 r x = 2
  · rw [exchangeDecision_two r par x h2]
    constructor
    · intro h
      cases h
    · rintro (⟨h, _⟩ | h) <;> omega
  · by_cases h1 : passCount3 r x = 1
    · rw [exchangeDecision_one r par x h1]
      constructor
      · intro h
        cases hp : par x with
        | none => exact Or.inl ⟨h1, rfl⟩
        | some p =>
          rw [hp, Option.map_some] at h
          cases h
      · rintro (⟨_, hp⟩ | h)
        · rw [hp]
          rfl
        · omega
    · by_cases h0 : passCount3 r x = 0
      · rw [exchangeDecision_zero r par x h0]
        constructor
        · intro h
          cases h
        · rintro (⟨h, _⟩ | h) <;> omega
      · rw [exchangeDecision_malformed r par x (by omega)]
        exact ⟨fun _ => Or.inr (by omega), fun _ => rfl⟩

/-- A resolved decision at a passed cell only (a cell off the replay is resolved "not exchanged"). -/
theorem exchangeDecision_true_count (x : Cell) (h : exchangeDecision r par x = some true) : 0 < passCount3 r x := by
  rcases (exchangeDecision_true_iff r par x).mp h with h2 | ⟨h1, _⟩ <;> omega

end Decision

/-! ## Finite exchange and unresolved data -/

/-- The resolved-exchanged cells of the replay. -/
def exchangeCells (r : ReplayResult) (par : Cell → Option Parity) : List Cell :=
  (replayCells r).filter (fun x => decide (exchangeDecision r par x = some true))

/-- The unresolved cells of the replay. -/
def unresolvedCells (r : ReplayResult) (par : Cell → Option Parity) : List Cell :=
  (replayCells r).filter (fun x => decide (exchangeDecision r par x = none))

section Data
variable (r : ReplayResult) (par : Cell → Option Parity)

theorem mem_exchangeCells (x : Cell) : x ∈ exchangeCells r par ↔ x ∈ replayCells r ∧ exchangeDecision r par x = some true := by
  unfold exchangeCells
  rw [List.mem_filter, decide_eq_true_iff]

/-- **Membership of the exchange data**: passed twice, or passed once with parity 1. -/
theorem mem_exchangeCells_iff (x : Cell) :
    x ∈ exchangeCells r par ↔ (passCount3 r x = 2 ∨ (passCount3 r x = 1 ∧ par x = some 1)) := by
  rw [mem_exchangeCells, exchangeDecision_true_iff, mem_replayCells_iff_count]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    rcases h with h2 | ⟨h1, _⟩ <;> omega

theorem mem_unresolvedCells (x : Cell) : x ∈ unresolvedCells r par ↔ x ∈ replayCells r ∧ exchangeDecision r par x = none := by
  unfold unresolvedCells
  rw [List.mem_filter, decide_eq_true_iff]

/-- **Membership of the unresolved data**: passed once with a missing parity, or a malformed count. -/
theorem mem_unresolvedCells_iff (x : Cell) :
    x ∈ unresolvedCells r par ↔ ((passCount3 r x = 1 ∧ par x = none) ∨ 2 < passCount3 r x) := by
  rw [mem_unresolvedCells, exchangeDecision_none_iff, mem_replayCells_iff_count]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨h1, _⟩ | h <;> omega

theorem exchangeCells_subset (x : Cell) (h : x ∈ exchangeCells r par) : x ∈ replayCells r :=
  ((mem_exchangeCells r par x).mp h).1

theorem exchangeCells_nodup : (exchangeCells r par).Nodup :=
  List.Nodup.sublist List.filter_sublist (replayCells_nodup r)

theorem unresolvedCells_nodup : (unresolvedCells r par).Nodup :=
  List.Nodup.sublist List.filter_sublist (replayCells_nodup r)

/-- The cells the replay passes more than twice: an unsupported count, never genuine curve data. -/
def malformedCells : List Cell :=
  (replayCells r).filter (fun x => decide (2 < passCount3 r x))

/-- **Membership of the malformed data**: an unsupported count. -/
theorem mem_malformedCells_iff (x : Cell) : x ∈ malformedCells r ↔ 2 < passCount3 r x := by
  unfold malformedCells
  rw [List.mem_filter, decide_eq_true_iff, mem_replayCells_iff_count]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

theorem malformedCells_nodup : (malformedCells r).Nodup :=
  List.Nodup.sublist List.filter_sublist (replayCells_nodup r)

/-- An unresolved cell is a malformed one or a singly passed cell whose parity is missing; the malformed data
distinguishes the two. -/
theorem mem_unresolvedCells_cases (x : Cell) :
    x ∈ unresolvedCells r par ↔ (x ∈ malformedCells r ∨ (passCount3 r x = 1 ∧ par x = none)) := by
  rw [mem_unresolvedCells_iff, mem_malformedCells_iff, or_comm]

theorem malformedCells_subset_unresolved (x : Cell) (h : x ∈ malformedCells r) : x ∈ unresolvedCells r par :=
  (mem_unresolvedCells_cases r par x).mpr (Or.inl h)

/-! ## The finite readiness check -/

/-- Every cell of the replay has at most two passes and every singly passed cell has a parity value. -/
def readiness8 : Bool :=
  (replayCells r).all (fun x => decide (passCount3 r x ≤ 2 ∧ (passCount3 r x = 1 → (par x).isSome = true)))

theorem readiness8_iff :
    readiness8 r par = true ↔ ∀ x ∈ replayCells r, passCount3 r x ≤ 2 ∧ (passCount3 r x = 1 → ∃ p, par x = some p) := by
  unfold readiness8
  rw [List.all_eq_true]
  constructor
  · intro h x hx
    obtain ⟨h1, h2⟩ := decide_eq_true_iff.mp (h x hx)
    exact ⟨h1, fun hc => Option.isSome_iff_exists.mp (h2 hc)⟩
  · intro h x hx
    obtain ⟨h1, h2⟩ := h x hx
    exact decide_eq_true_iff.mpr ⟨h1, fun hc => Option.isSome_iff_exists.mpr (h2 hc)⟩

/-- When the check holds, every cell's decision is resolved. -/
theorem readiness8_decided (h : readiness8 r par = true) (x : Cell) : ∃ d, exchangeDecision r par x = some d := by
  have h' := (readiness8_iff r par).mp h
  by_cases h0 : passCount3 r x = 0
  · exact ⟨false, exchangeDecision_zero r par x h0⟩
  · have hx : x ∈ replayCells r := (mem_replayCells_iff_count r x).mpr (by omega)
    obtain ⟨hle, hone⟩ := h' x hx
    by_cases h2 : passCount3 r x = 2
    · exact ⟨true, exchangeDecision_two r par x h2⟩
    · have h1 : passCount3 r x = 1 := by omega
      obtain ⟨p, hp⟩ := hone h1
      refine ⟨decide (p = 1), ?_⟩
      rw [exchangeDecision_one r par x h1, hp, Option.map_some]

theorem readiness8_unresolved_nil (h : readiness8 r par = true) : unresolvedCells r par = [] := by
  cases hu : unresolvedCells r par with
  | nil => rfl
  | cons x l =>
    exfalso
    have hx : x ∈ unresolvedCells r par := by
      rw [hu]
      exact List.mem_cons_self ..
    obtain ⟨_, hd⟩ := (mem_unresolvedCells r par x).mp hx
    obtain ⟨d, hd'⟩ := readiness8_decided r par h x
    rw [hd] at hd'
    cases hd'

/-- When the check holds, no count is unsupported. -/
theorem readiness8_malformed_nil (h : readiness8 r par = true) : malformedCells r = [] := by
  cases hu : malformedCells r with
  | nil => rfl
  | cons x l =>
    exfalso
    have hx : x ∈ malformedCells r := by
      rw [hu]
      exact List.mem_cons_self ..
    rw [mem_malformedCells_iff] at hx
    have hle := ((readiness8_iff r par).mp h x ((mem_replayCells_iff_count r x).mpr (by omega))).1
    omega

end Data

/-! ## Canonical sites -/

/-- For each singly passed exchanged cell, the other arc's entry representative from the recorded role entry. -/
def canonicalSites (r : ReplayResult) (par : Cell → Option Parity) : List (Cell × Side) :=
  ((replayStates r).filter (fun s => decide (passCount3 r s.cell = 1 ∧ par s.cell = some 1))).map
    (fun s => (s.cell, otherEntry s.cell s.side))

section Sites
variable (r : ReplayResult) (par : Cell → Option Parity)

/-- **Exact membership and provenance.** -/
theorem mem_canonicalSites (x : Cell) (u : Side) :
    (x, u) ∈ canonicalSites r par ↔
      ∃ s ∈ replayStates r, s.cell = x ∧ passCount3 r x = 1 ∧ par x = some 1 ∧ u = otherEntry x s.side := by
  unfold canonicalSites
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, hxu⟩
    obtain ⟨hmem, hp⟩ := List.mem_filter.mp hs
    obtain ⟨h1, hpar⟩ := decide_eq_true_iff.mp hp
    have hx : s.cell = x := (Prod.mk.inj hxu).1
    have hu : otherEntry s.cell s.side = u := (Prod.mk.inj hxu).2
    subst hx
    exact ⟨s, hmem, rfl, h1, hpar, hu.symm⟩
  · rintro ⟨s, hs, rfl, h1, hpar, rfl⟩
    exact ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true_iff.mpr ⟨h1, hpar⟩⟩, rfl⟩

/-- **Entry orientation** of every site representative. -/
theorem canonicalSites_entry (x : Cell) (u : Side) (h : (x, u) ∈ canonicalSites r par) :
    TruchetOrientation.isEntry (⟨x, u⟩ : LatticeHalfEdge) = true := by
  obtain ⟨s, _, _, _, _, rfl⟩ := (mem_canonicalSites r par x u).mp h
  rw [isEntry_eq']
  exact otherEntry_entry x s.side

/-- **No doubly passed cell is a site**: every site cell is passed exactly once. -/
theorem canonicalSites_count_one (x : Cell) (u : Side) (h : (x, u) ∈ canonicalSites r par) : passCount3 r x = 1 := by
  obtain ⟨_, _, _, h1, _, _⟩ := (mem_canonicalSites r par x u).mp h
  exact h1

/-- Every site cell is a resolved exchanged cell. -/
theorem canonicalSites_exchanged (x : Cell) (u : Side) (h : (x, u) ∈ canonicalSites r par) : x ∈ exchangeCells r par := by
  obtain ⟨_, _, _, h1, hpar, _⟩ := (mem_canonicalSites r par x u).mp h
  exact (mem_exchangeCells_iff r par x).mpr (Or.inr ⟨h1, hpar⟩)

/-- Conversely every singly passed exchanged cell has a site. -/
theorem canonicalSites_covers (x : Cell) (h1 : passCount3 r x = 1) (hpar : par x = some 1) :
    ∃ u, (x, u) ∈ canonicalSites r par := by
  have hpos : 0 < passCount3 r x := by omega
  obtain ⟨s, hs, hsx⟩ := (mem_replayCells r x).mp ((mem_replayCells_iff_count r x).mpr hpos)
  exact ⟨otherEntry x s.side, (mem_canonicalSites r par x _).mpr ⟨s, hs, hsx, h1, hpar, rfl⟩⟩

theorem canonicalSites_filter_countP_le_one (x : Cell) :
    ((replayStates r).filter (fun s => decide (passCount3 r s.cell = 1 ∧ par s.cell = some 1))).countP
      (fun s => decide (s.cell = x)) ≤ 1 := by
  by_cases hpos : 0 < ((replayStates r).filter (fun s => decide (passCount3 r s.cell = 1 ∧ par s.cell = some 1))).countP
      (fun s => decide (s.cell = x))
  · obtain ⟨s, hs, hsx⟩ := List.countP_pos_iff.mp hpos
    obtain ⟨_, hp⟩ := List.mem_filter.mp hs
    have hp' : passCount3 r s.cell = 1 ∧ par s.cell = some 1 := decide_eq_true_iff.mp hp
    have hx : s.cell = x := decide_eq_true_iff.mp hsx
    have hsub : ((replayStates r).filter (fun s => decide (passCount3 r s.cell = 1 ∧ par s.cell = some 1))).Sublist
        (replayStates r) := List.filter_sublist
    have hle := List.Sublist.countP_le (p := fun s : LatticeHalfEdge => decide (s.cell = x)) hsub
    have hone : (replayStates r).countP (fun s => decide (s.cell = x)) = 1 := by
      show passCountOf (replayStates r) x = 1
      rw [← passCount3_eq_states, ← hx]
      exact hp'.1
    omega
  · omega

/-- **One site per cell**: the sites have pairwise distinct cells. -/
theorem canonicalSites_cells_pairwise : (canonicalSites r par).Pairwise (fun s s' => s.1 ≠ s'.1) := by
  unfold canonicalSites
  rw [List.pairwise_map]
  exact pairwise_cell_of_countP_le_one _ (canonicalSites_filter_countP_le_one r par)

theorem canonicalSites_cells_nodup : ((canonicalSites r par).map Prod.fst).Nodup := by
  show List.Pairwise _ _
  rw [List.pairwise_map]
  exact canonicalSites_cells_pairwise r par

/-- **No duplicate sites.** -/
theorem canonicalSites_nodup : (canonicalSites r par).Nodup := by
  show List.Pairwise _ _
  exact List.Pairwise.imp (fun h heq => h (congrArg Prod.fst heq)) (canonicalSites_cells_pairwise r par)

/-- Two sites at one cell are the same site. -/
theorem pairwise_fst_unique : ∀ (l : List (Cell × Side)), l.Pairwise (fun s s' => s.1 ≠ s'.1) →
    ∀ a ∈ l, ∀ a' ∈ l, a.1 = a'.1 → a = a'
  | [], _, a, h, _, _, _ => by cases h
  | b :: l, hp, a, h, a', h', hc => by
    obtain ⟨hb, hl⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp h with h1 | h1
    · rcases List.mem_cons.mp h' with h2 | h2
      · rw [h1, h2]
      · subst h1
        exact absurd hc (hb a' h2)
    · rcases List.mem_cons.mp h' with h2 | h2
      · subst h2
        exact absurd hc.symm (hb a h1)
      · exact pairwise_fst_unique l hl a h1 a' h2 hc

theorem canonicalSites_unique_cell (x : Cell) (u u' : Side) (h : (x, u) ∈ canonicalSites r par)
    (h' : (x, u') ∈ canonicalSites r par) : u = u' :=
  congrArg Prod.snd (pairwise_fst_unique _ (canonicalSites_cells_pairwise r par) (x, u) h (x, u') h' rfl)

end Sites

/-- The other entry-pair member of the unique entry side on a singly passed cell's curve is off the curve. -/
theorem other_entry_off_single (σ : SymbolField) (x : Cell) (s : Side) (h1 : visitCount σ x = 1)
    (hs : OnGamma σ ⟨x, s⟩) (hent : entryB (oddColour x) s = true) : ¬ OnGamma σ ⟨x, otherEntry x s⟩ := by
  rcases otherEntry_pair x s hent with ⟨hs', ho⟩ | ⟨hs', ho⟩
  · rw [ho]
    rcases (visitCount_one_iff σ x).mp h1 with ⟨_, hn⟩ | ⟨hn, _⟩
    · exact hn
    · exfalso
      apply hn
      rw [← hs']
      exact hs
  · rw [ho]
    rcases (visitCount_one_iff σ x).mp h1 with ⟨_, hn⟩ | ⟨hn, _⟩
    · exfalso
      apply hn
      rw [← hs']
      exact hs
    · exact hn

/-- The packaged node-(8) data. -/
structure ExchangeData where
  exchanged : List Cell
  unresolved : List Cell
  malformed : List Cell
  sites : List (Cell × Side)

def exchangeData (r : ReplayResult) (par : Cell → Option Parity) : ExchangeData :=
  ⟨exchangeCells r par, unresolvedCells r par, malformedCells r, canonicalSites r par⟩

theorem exchangeData_exchanged (r : ReplayResult) (par : Cell → Option Parity) :
    (exchangeData r par).exchanged = exchangeCells r par := rfl

theorem exchangeData_unresolved (r : ReplayResult) (par : Cell → Option Parity) :
    (exchangeData r par).unresolved = unresolvedCells r par := rfl

theorem exchangeData_malformed (r : ReplayResult) (par : Cell → Option Parity) :
    (exchangeData r par).malformed = malformedCells r := rfl

theorem exchangeData_sites (r : ReplayResult) (par : Cell → Option Parity) :
    (exchangeData r par).sites = canonicalSites r par := rfl

end TurmiteLean.Parity
