import TurmiteLean.Parity.Visited2Lookup

/-!
# The finite visitedness table with exact accounting

`visTable R ov dom` processes a domain list in order — one instrumented lookup `visited2Q` per cell — and retains
a finite table of (cell, value) entries together with the ordered questions; structural recursion on the list,
no fuel parameter. `tableLookup tbl u` reads the first entry at a cell.

Proved for arbitrary records, oracles and lists: the table's keys are the domain list in order — exact domain
coverage, unique keys for a duplicate-free domain (`visTable_keys`, `visTable_length`, `visTable_keys_nodup`);
membership with provenance (`visTable_mem`: an entry is a domain cell with its looked-up value, `true` and
`false` alike); the projection laws (`tableLookup_visTable`: on the domain the lookup returns the looked-up
value; `tableLookup_none`: no entry outside the domain); the transcript membership (`visTable_transcript_mem`),
no question on a forced or stored cell and every question a visitedness question at a non-forced domain cell
outside the original dom(N) with the oracle's own answer (`visTable_query_cells`, `visTable_visOutside`,
`visTable_lawful`); the event bound from the domain size (`visTable_transcript_length`); at most one question
per cell WITHIN THIS CONSTRUCTION for a duplicate-free domain (`visTable_query_once` — no global uniqueness or
saving across earlier stages is claimed); and finite-footprint determinism (`visTable_det`).

At an actual return of a block-aligned start realising the record, with a correct T_i visitedness oracle, every
entry is the actual T_{i+2} visited flag of its cell (`visTable_entry_correct`, `tableLookup_correct`) — for
ANY domain list; the identification of the domain is the business of `Visited2Domain.lean`.
-/

namespace TurmiteLean.Parity
open Classical

/-- A visitedness table: cells with their values, in processing order. -/
abbrev VisTable := List (Cell × Bool)

/-- The first entry at a cell. -/
def tableLookup : VisTable → Cell → Option Bool
  | [], _ => none
  | (x, b) :: t, u => if x = u then some b else tableLookup t u

theorem tableLookup_nil (u : Cell) : tableLookup [] u = none := rfl

theorem tableLookup_cons_eq (x : Cell) (b : Bool) (t : VisTable) (u : Cell) (h : x = u) :
    tableLookup ((x, b) :: t) u = some b := by
  simp only [tableLookup, h, ↓reduceIte]

theorem tableLookup_cons_ne (x : Cell) (b : Bool) (t : VisTable) (u : Cell) (h : ¬ x = u) :
    tableLookup ((x, b) :: t) u = tableLookup t u := by
  simp only [tableLookup, h, ↓reduceIte]

/-- A question at a cell (a rotor or visitedness question there). -/
def Query.atCell (u : Cell) : Query → Bool
  | .vis x _ => decide (x = u)
  | .rotor x _ => decide (x = u)

section Table
variable (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- **The table construction**: one lookup per domain cell, in order, every value and every question retained. -/
noncomputable def visTable : List Cell → VisTable × List Query
  | [] => ([], [])
  | u :: rest => ((u, (visited2Q R ov u).1) :: (visTable rest).1, (visited2Q R ov u).2 ++ (visTable rest).2)

theorem visTable_nil : visTable R ov [] = ([], []) := rfl

theorem visTable_cons (u : Cell) (rest : List Cell) :
    visTable R ov (u :: rest) =
      ((u, (visited2Q R ov u).1) :: (visTable R ov rest).1, (visited2Q R ov u).2 ++ (visTable R ov rest).2) := rfl

/-- **Exact domain coverage**: the keys are the domain list, in order. -/
theorem visTable_keys : ∀ dom : List Cell, (visTable R ov dom).1.map Prod.fst = dom
  | [] => rfl
  | u :: rest => by
    rw [visTable_cons, List.map_cons, visTable_keys rest]

theorem visTable_length (dom : List Cell) : (visTable R ov dom).1.length = dom.length := by
  have h := congrArg List.length (visTable_keys R ov dom)
  rw [List.length_map] at h
  exact h

/-- **Unique keys** for a duplicate-free domain. -/
theorem visTable_keys_nodup (dom : List Cell) (h : dom.Nodup) : ((visTable R ov dom).1.map Prod.fst).Nodup := by
  rw [visTable_keys]
  exact h

/-- **Membership with provenance**: an entry is a domain cell with its looked-up value — `true` and `false`
alike, nothing is coerced. -/
theorem visTable_mem : ∀ (dom : List Cell) (u : Cell) (b : Bool),
    (u, b) ∈ (visTable R ov dom).1 ↔ (u ∈ dom ∧ b = visited2 R ov u)
  | [], u, b => by
    constructor
    · intro h
      cases h
    · rintro ⟨h, _⟩
      cases h
  | v :: rest, u, b => by
    rw [visTable_cons, List.mem_cons, visTable_mem rest u b, List.mem_cons]
    constructor
    · rintro (h | ⟨hu, hb⟩)
      · have h1 : u = v := (Prod.mk.inj h).1
        have h2 : b = (visited2Q R ov v).1 := (Prod.mk.inj h).2
        rw [h1, h2, visited2Q_fst]
        exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr hu, hb⟩
    · rintro ⟨hu | hu, hb⟩
      · subst hu
        left
        rw [hb, visited2Q_fst]
      · exact Or.inr ⟨hu, hb⟩

/-- **Projection law**: on the domain the lookup returns the looked-up value. -/
theorem tableLookup_visTable : ∀ (dom : List Cell) (u : Cell), u ∈ dom →
    tableLookup (visTable R ov dom).1 u = some (visited2 R ov u)
  | [], u, h => by cases h
  | v :: rest, u, h => by
    show tableLookup ((v, (visited2Q R ov v).1) :: (visTable R ov rest).1) u = _
    by_cases hv : v = u
    · rw [tableLookup_cons_eq _ _ _ _ hv, visited2Q_fst, hv]
    · rw [tableLookup_cons_ne _ _ _ _ hv]
      rcases List.mem_cons.mp h with h' | h'
      · exact absurd h'.symm hv
      · exact tableLookup_visTable rest u h'

/-- **No entry outside the domain.** -/
theorem tableLookup_none : ∀ (dom : List Cell) (u : Cell), u ∉ dom → tableLookup (visTable R ov dom).1 u = none
  | [], _, _ => rfl
  | v :: rest, u, h => by
    show tableLookup ((v, (visited2Q R ov v).1) :: (visTable R ov rest).1) u = none
    have hv : ¬ v = u := fun hv => h (List.mem_cons.mpr (Or.inl hv.symm))
    rw [tableLookup_cons_ne _ _ _ _ hv]
    exact tableLookup_none rest u (fun h' => h (List.mem_cons_of_mem _ h'))

theorem tableLookup_isSome_iff (dom : List Cell) (u : Cell) :
    (tableLookup (visTable R ov dom).1 u).isSome = true ↔ u ∈ dom := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hu
    rw [tableLookup_none R ov dom u hu] at h
    cases h
  · intro hu
    rw [tableLookup_visTable R ov dom u hu]
    rfl

/-! ### The transcript -/

theorem visTable_transcript_mem : ∀ (dom : List Cell) (q : Query),
    q ∈ (visTable R ov dom).2 ↔ ∃ u ∈ dom, q ∈ (visited2Q R ov u).2
  | [], q => by
    constructor
    · intro h
      cases h
    · rintro ⟨u, h, _⟩
      cases h
  | v :: rest, q => by
    show q ∈ (visited2Q R ov v).2 ++ (visTable R ov rest).2 ↔ _
    rw [List.mem_append, visTable_transcript_mem rest q]
    constructor
    · rintro (h | ⟨u, hu, hq⟩)
      · exact ⟨v, List.mem_cons_self .., h⟩
      · exact ⟨u, List.mem_cons_of_mem _ hu, hq⟩
    · rintro ⟨u, hu, hq⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact Or.inl hq
      · exact Or.inr ⟨u, hu', hq⟩

/-- **Questions arise only at non-forced domain cells outside the original dom(N)**, with the oracle's own
answer: no question on a stored or forced-visited cell, none outside the domain. -/
theorem visTable_query_cells (dom : List Cell) (q : Query) (hq : q ∈ (visTable R ov dom).2) :
    ∃ u ∈ dom, ∃ hn : ¬ R.erase.NDom u, ¬ ForcedVisited R u ∧ q = .vis u (ov ⟨u, hn⟩) := by
  obtain ⟨u, hu, hq'⟩ := (visTable_transcript_mem R ov dom q).mp hq
  obtain ⟨hn, hf, rfl⟩ := visited2Q_visOnly R ov u q hq'
  exact ⟨u, hu, hn, hf, rfl⟩

theorem visTable_visOutside (dom : List Cell) : ∀ q ∈ (visTable R ov dom).2, q.VisOutside R := by
  intro q hq
  obtain ⟨_, _, hn, _, rfl⟩ := visTable_query_cells R ov dom q hq
  exact hn

theorem visTable_lawful (dom : List Cell) : ∀ q ∈ (visTable R ov dom).2, q.Lawful R :=
  fun q hq => Query.lawful_of_visOutside R q (visTable_visOutside R ov dom q hq)

/-- **Event bound from the domain size**: at most one question per processed cell. -/
theorem visTable_transcript_length : ∀ dom : List Cell, (visTable R ov dom).2.length ≤ dom.length
  | [] => Nat.le_refl 0
  | v :: rest => by
    show ((visited2Q R ov v).2 ++ (visTable R ov rest).2).length ≤ rest.length + 1
    rw [List.length_append]
    have h1 := visited2Q_length R ov v
    have h2 := visTable_transcript_length rest
    omega

theorem visTable_countP_zero (dom : List Cell) (u : Cell) (hu : u ∉ dom) :
    (visTable R ov dom).2.countP (Query.atCell u) = 0 := by
  rw [List.countP_eq_zero]
  intro q hq
  obtain ⟨x, hx, hn, _, rfl⟩ := visTable_query_cells R ov dom q hq
  show ¬ decide (x = u) = true
  intro h
  exact hu ((decide_eq_true_iff.mp h) ▸ hx)

/-- **At most one question per cell within this construction** (duplicate-free domain). Scoped to the table:
no global query uniqueness and no saving across earlier stages is claimed. -/
theorem visTable_query_once : ∀ (dom : List Cell), dom.Nodup → ∀ u : Cell,
    (visTable R ov dom).2.countP (Query.atCell u) ≤ 1
  | [], _, u => by
    show List.countP (Query.atCell u) [] ≤ 1
    rw [List.countP_nil]
    exact Nat.zero_le 1
  | v :: rest, hnd, u => by
    obtain ⟨hv, hrest⟩ := List.nodup_cons.mp hnd
    show ((visited2Q R ov v).2 ++ (visTable R ov rest).2).countP (Query.atCell u) ≤ 1
    rw [List.countP_append]
    by_cases hvu : v = u
    · subst hvu
      rw [visTable_countP_zero R ov rest v hv]
      have h1 : (visited2Q R ov v).2.countP (Query.atCell v) ≤ (visited2Q R ov v).2.length := List.countP_le_length
      have h2 := visited2Q_length R ov v
      omega
    · have h0 : (visited2Q R ov v).2.countP (Query.atCell u) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq
        obtain ⟨_, _, rfl⟩ := visited2Q_visOnly R ov v q hq
        show ¬ decide (v = u) = true
        intro h
        exact hvu (decide_eq_true_iff.mp h)
      rw [h0]
      have := visTable_query_once rest hrest u
      omega

/-- **Finite-footprint determinism**: an oracle returning the recorded answers on the recorded questions gives
the same table and the same transcript. -/
theorem visTable_det (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) : ∀ (dom : List Cell),
    (∀ q ∈ (visTable R ov dom).2, q.AgreesVis R ov') → visTable R ov' dom = visTable R ov dom
  | [], _ => rfl
  | v :: rest, h => by
    have hh : ∀ q ∈ (visited2Q R ov v).2, q.AgreesVis R ov' :=
      fun q hq => h q (by show q ∈ (visited2Q R ov v).2 ++ _; exact List.mem_append.mpr (Or.inl hq))
    have hr : ∀ q ∈ (visTable R ov rest).2, q.AgreesVis R ov' :=
      fun q hq => h q (by show q ∈ (visited2Q R ov v).2 ++ _; exact List.mem_append.mpr (Or.inr hq))
    rw [visTable_cons, visTable_cons, visited2Q_det R ov ov' v hh, visTable_det ov' rest hr]

end Table

/-! ## At an actual return: every entry is the T_{i+2} visited flag -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

theorem visTable_entry_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (dom : List Cell)
    (u : Cell) (b : Bool) (h : (u, b) ∈ (visTable R ov dom).1) :
    b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u := by
  obtain ⟨_, hb'⟩ := (visTable_mem R ov dom u b).mp h
  rw [hb']
  exact visited2_correct hR hb ov hov u

theorem tableLookup_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (dom : List Cell)
    (u : Cell) (hu : u ∈ dom) :
    tableLookup (visTable R ov dom).1 u = some ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) := by
  rw [tableLookup_visTable R ov dom u hu, visited2_correct hR hb ov hov u]

end Actual

end TurmiteLean.Parity
