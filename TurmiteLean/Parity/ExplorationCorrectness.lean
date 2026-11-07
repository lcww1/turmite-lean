import TurmiteLean.Parity.ExplorationInvariants
import TurmiteLean.Parity.FiniteProjection

/-!
# Lawful visited-set exploration: termination, actual-history correctness and the frontier theorem

Item 4 and the frontier theorem of item 5 of the lawful-exploration commission, through the reviewed visited-set foundations of `VisitedSet.lean`.
The general theorems hold at every actual return T_i of every block-aligned start σ₀, for a record realising it
(`RealisesArcs R σ₀ i`) and a correct visitedness oracle (`VisOracleCorrect σ₀ hb i R.erase ov`); these are
hypotheses of the theorems, never inputs of the explorer, which still receives only `R`, `ov` and the fuel. Write
V for the actual visited set `(W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited`.

* Soundness (`exploration_sound`): every positive answer is a genuinely visited cell — the captured answers are
  the T_i lookups, and the lookup is V (`visitedLookup_correct_arcs`).
* The bound (`exploration_lookups_le`): for EVERY list L presenting V, at most 1 + 4 · |L| cells are discovered
  and processed — every discovered cell is the origin or a neighbour of a cell of E ⊆ V, and the discovered cells
  are duplicate-free. For a duplicate-free presentation (one exists, `exists_nodup_visited_presentation`; all have
  the same length m, the number of distinct visited cells, `nodup_presentation_length_eq`) this is 1 + 4m
  (`exploration_bound_distinct`). The presentation is a hypothesis of these theorems only, not an input.
* Termination (`exploration_complete_of_fuel`, `exploration_terminates`), with the precise convention: fuel counts
  processed cells and an empty queue is detected without consuming a unit, so 1 + 4 · |L| units suffice. Proof by
  counting: with work still pending no step was skipped, so the processed cells number the fuel, and one pending
  cell more is discovered than processed.
* Completeness on completion (`exploration_presents_lookup_of`, `exploration_complete_of`): on an empty queue, E
  is exactly V. The zero return is handled separately (`exploration_zero_return`: nothing is visited, E is empty,
  and one unit of fuel completes). At a positive return the origin is visited and is the first processed cell,
  and E is closed under the neighbours on which the lookup answers true; `visitedLookup_closure_of` — that is,
  `visited_closure`, the walk's actual path — then forces every visited cell into E. A finite negative frontier
  alone is not enough: without the path a visited cell far from E would be consistent with every answer on E ∪ F.
* Packaged: `exploration_correct_at_return`, and its blank form `exploration_correct_at_blank_return`, which holds
  at every index j and so at every odd blank return. No oddness, reflection, rotor or parity hypothesis appears:
  none is needed.

* **The frontier theorem** (`frontier_complete_of`, `frontier_complete`, `frontier_complete_blank`), a statement
  distinct from the equality of two executions (`exploration_det`): if the first execution completes, every other
  AUTHENTIC return realising the same R, possibly with a different index, whose visitedness oracle agrees on that
  finite transcript, has exactly the visited set E. Its completeness comes from ITS OWN authenticity and the
  walk's connectivity (`exploration_complete_of` applied to it, after determinism): no equality of global oracle
  functions is assumed and its visited set is not supplied. In the strongest form the first input need not be
  authentic at all; with both authentic the two visited sets coincide.

For inauthentic inputs nothing here applies: only the invariants, the determinism and the fuelled behaviour of
`ExplorationInvariants.lean` hold, and no completeness or authenticity detection is claimed.
-/

namespace TurmiteLean.Parity

/-- **Soundness.** At an authentic return every positive answer describes a genuinely visited cell. -/
theorem exploration_sound (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) (x : Cell)
    (hx : x ∈ (exploration R ov fuel).positives) :
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true := by
  have h : true = visitedLookup R.erase ov x := exploration_answers R ov fuel x true ((mem_positives _ x).mp hx)
  rw [visitedLookup_correct_arcs σ₀ hb i R hR ov hov x] at h
  exact h.symm

/-- Every discovered cell is the origin or a neighbour of a genuinely visited cell. -/
theorem exploration_discovered_subset (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) (L : List Cell)
    (hL : ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ L) :
    ∀ y ∈ (exploration R ov fuel).discovered, y ∈ (0, 0) :: L.flatMap neighbours4 := by
  intro y hy
  rcases exploration_provenance R ov fuel y hy with h0 | ⟨x, hx, d, hxd⟩
  · rw [h0]
    exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨x, (hL x).mp (exploration_sound σ₀ hb i R ov hR hov fuel x hx),
      (mem_neighbours4 x y).mpr ⟨d, hxd⟩⟩

/-- At most 1 + 4 · |L| discovered cells, for every list L presenting the visited set. -/
theorem exploration_discovered_le (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) (L : List Cell)
    (hL : ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ L) :
    (exploration R ov fuel).discovered.length ≤ 1 + 4 * L.length := by
  have h := (exploration_discovered_nodup R ov fuel).length_le_of_subset
    (fun y hy => exploration_discovered_subset σ₀ hb i R ov hR hov fuel L hL y hy)
  rw [List.length_cons, flatMap_neighbours4_length] at h
  omega

/-- **The bound.** At most 1 + 4 · |L| lookups, for every list L presenting the visited set. -/
theorem exploration_lookups_le (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) (L : List Cell)
    (hL : ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ L) :
    (exploration R ov fuel).processed.length ≤ 1 + 4 * L.length := by
  have h1 := exploration_discovered_le σ₀ hb i R ov hR hov fuel L hL
  have h2 : (exploration R ov fuel).processed.length ≤ (exploration R ov fuel).discovered.length := by
    rw [exploration_discovered_eq, List.length_append, List.length_map]
    exact Nat.le_add_right _ _
  omega

/-- **Termination with the precise convention.** Fuel counts processed cells and an empty queue is detected without
consuming a unit, so `1 + 4 * L.length` units suffice for every list L presenting the visited set (for the zero
return, L = [], one unit processes the origin, which answers false, and the queue is then empty). -/
theorem exploration_complete_of_fuel (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (L : List Cell)
    (hL : ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ L) (fuel : Nat) :
    1 + 4 * L.length ≤ fuel → (exploration R ov fuel).queue = [] := by
  intro hfuel
  apply Classical.byContradiction
  intro hne
  have hlen : (exploration R ov fuel).lookups = fuel := exploration_lookups_eq_fuel_of_pending R ov fuel hne
  have hdisc := exploration_discovered_le σ₀ hb i R ov hR hov fuel L hL
  have hq : 0 < (exploration R ov fuel).queue.length := List.length_pos_iff.mpr hne
  have hfifo : (exploration R ov fuel).discovered.length =
      (exploration R ov fuel).processed.length + (exploration R ov fuel).queue.length := by
    rw [exploration_discovered_eq, List.length_append, List.length_map]
  have hlk : (exploration R ov fuel).lookups = (exploration R ov fuel).processed.length := rfl
  omega

/-- A duplicate-free presentation of the visited set exists at every time. -/
theorem exists_nodup_visited_presentation (σ₀ : SymbolField) (n : Nat) :
    ∃ L : List Cell, L.Nodup ∧ ∀ x : Cell, (W σ₀ n).visited x = true ↔ x ∈ L := by
  obtain ⟨L, _, hL⟩ := visited_finite σ₀ n
  obtain ⟨L', hnd, _, hmem⟩ := exists_nodup_presentation L
  exact ⟨L', hnd, fun x => (hL x).trans (hmem x).symm⟩

/-- Duplicate-free presentations of one set have one length: m, the number of distinct cells, is well defined. -/
theorem nodup_presentation_length_eq (L L' : List Cell) (hL : L.Nodup) (hL' : L'.Nodup)
    (h : ∀ x : Cell, x ∈ L ↔ x ∈ L') : L.length = L'.length :=
  Nat.le_antisymm (hL.length_le_of_subset (fun x hx => (h x).mp hx))
    (hL'.length_le_of_subset (fun x hx => (h x).mpr hx))

/-- **Termination.** At an authentic return the exploration eventually completes. -/
theorem exploration_terminates (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) : ∃ fuel : Nat, (exploration R ov fuel).queue = [] := by
  obtain ⟨L, _, hL⟩ := visited_finite σ₀ (returnTime σ₀ hb.finiteRotorSupport i)
  exact ⟨1 + 4 * L.length, exploration_complete_of_fuel σ₀ hb i R ov hR hov L hL _ (Nat.le_refl _)⟩

/-- **The 1 + 4m bound**, m the number of distinct visited cells: there is a duplicate-free presentation L of the
visited set (so |L| = m) with at most 1 + 4 · |L| lookups, and 1 + 4 · |L| units of fuel complete the run. -/
theorem exploration_bound_distinct (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) :
    ∃ L : List Cell, L.Nodup ∧
      (∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ L) ∧
      (exploration R ov fuel).processed.length ≤ 1 + 4 * L.length ∧
      (1 + 4 * L.length ≤ fuel → (exploration R ov fuel).queue = []) := by
  obtain ⟨L, hnd, hL⟩ := exists_nodup_visited_presentation σ₀ (returnTime σ₀ hb.finiteRotorSupport i)
  exact ⟨L, hnd, hL, exploration_lookups_le σ₀ hb i R ov hR hov fuel L hL,
    exploration_complete_of_fuel σ₀ hb i R ov hR hov L hL fuel⟩

/-- **The zero return, separately.** If T_i = 0 nothing is visited, E is empty for every fuel, and one unit of fuel
completes the run (the origin is processed and answers false). -/
theorem exploration_zero_return (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (hz : returnTime σ₀ hb.finiteRotorSupport i = 0) (fuel : Nat) :
    (∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = false) ∧
      (exploration R ov fuel).positives = [] ∧ (1 ≤ fuel → (exploration R ov fuel).queue = []) := by
  have hV : ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = false := by
    intro x
    rw [hz, (W_zero_fields σ₀).2.2.1]
    rfl
  have hL : ∀ x : Cell,
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ ([] : List Cell) := by
    intro x
    rw [hV x]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h List.not_mem_nil⟩
  refine ⟨hV, List.eq_nil_iff_forall_not_mem.mpr (fun x hx => ?_),
    exploration_complete_of_fuel σ₀ hb i R ov hR hov [] hL fuel⟩
  have h := exploration_sound σ₀ hb i R ov hR hov fuel x hx
  rw [hV x] at h
  exact Bool.false_ne_true h

/-- **Completeness, lookup form.** On completion at an authentic return (zero or positive), E is exactly the set of
cells on which the T_i lookup answers true. At a positive return this is `visitedLookup_closure_of`: the walk's
connectivity, not the size of the negative frontier. -/
theorem exploration_presents_lookup_of (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    ∀ x : Cell, visitedLookup R.erase ov x = true ↔ x ∈ (exploration R ov fuel).positives := by
  have hlk := visitedLookup_correct_arcs σ₀ hb i R hR ov hov
  rcases Nat.eq_zero_or_pos (returnTime σ₀ hb.finiteRotorSupport i) with hz | hpos
  · obtain ⟨hV, hnil, _⟩ := exploration_zero_return σ₀ hb i R ov hR hov hz fuel
    intro x
    rw [hlk x, hV x, hnil]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h List.not_mem_nil⟩
  · have h0 : (0, 0) ∈ (exploration R ov fuel).positives := by
      obtain ⟨b, hb0⟩ := exploration_mem_processed_of_discovered R ov fuel hc (0, 0)
        (exploration_origin_discovered R ov fuel)
      have hans : b = visitedLookup R.erase ov (0, 0) := exploration_answers R ov fuel (0, 0) b hb0
      rw [hlk, origin_visited σ₀ hpos] at hans
      rw [hans] at hb0
      exact (mem_positives _ _).mpr hb0
    exact visitedLookup_closure_of σ₀ hb i R ov (fun x => x ∈ (exploration R ov fuel).positives) hR hov h0
      (fun x hx => (exploration_answers R ov fuel x true ((mem_positives _ x).mp hx)).symm)
      (fun x d hx hv => exploration_positives_closed R ov fuel hc x hx d hv)

/-- **Completeness.** On completion at an authentic return, E is exactly the full visited set. -/
theorem exploration_complete_of (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    ∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔
      x ∈ (exploration R ov fuel).positives := by
  intro x
  rw [← visitedLookup_correct_arcs σ₀ hb i R hR ov hov x]
  exact exploration_presents_lookup_of σ₀ hb i R ov hR hov fuel hc x

/-- On completion the number of lookups is at most 1 + 4 · |E|, E itself being a duplicate-free presentation. -/
theorem exploration_lookups_le_of_complete (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) (hc : (exploration R ov fuel).queue = []) :
    (exploration R ov fuel).processed.length ≤ 1 + 4 * (exploration R ov fuel).positives.length :=
  exploration_lookups_le σ₀ hb i R ov hR hov fuel _ (exploration_complete_of σ₀ hb i R ov hR hov fuel hc)

/-- **Actual-history correctness at an authentic return**, the strongest general form: soundness; for every list L
presenting the visited set, the bound and sufficient fuel; on completion, E is the full visited set and every
neighbour of E has been processed and placed in E or F. -/
theorem exploration_correct_at_return (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R σ₀ i)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) :
    (∀ x ∈ (exploration R ov fuel).positives, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true) ∧
      (∀ L : List Cell, (∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔ x ∈ L) →
        (exploration R ov fuel).processed.length ≤ 1 + 4 * L.length ∧
          (1 + 4 * L.length ≤ fuel → (exploration R ov fuel).queue = [])) ∧
      ((exploration R ov fuel).queue = [] →
        (∀ x : Cell, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true ↔
          x ∈ (exploration R ov fuel).positives) ∧
        ∀ x ∈ (exploration R ov fuel).positives, ∀ d : Side,
          neighbour x d ∈ (exploration R ov fuel).positives ∨ neighbour x d ∈ (exploration R ov fuel).negatives) :=
  ⟨fun x hx => exploration_sound σ₀ hb i R ov hR hov fuel x hx,
    fun L hL => ⟨exploration_lookups_le σ₀ hb i R ov hR hov fuel L hL,
      exploration_complete_of_fuel σ₀ hb i R ov hR hov L hL fuel⟩,
    fun hc => ⟨exploration_complete_of σ₀ hb i R ov hR hov fuel hc, exploration_frontier R ov fuel hc⟩⟩

/-- **The blank specialisation**, at every index j and so at every odd blank return: no oddness, reflection,
rotor or parity hypothesis is needed. -/
theorem exploration_correct_at_blank_return (j : Nat) (R : StoredArcState)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hR : RealisesArcs R blank j)
    (hov : VisOracleCorrect blank blank_blockAligned j R.erase ov) (fuel : Nat) :
    (∀ x ∈ (exploration R ov fuel).positives,
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true) ∧
      (∀ L : List Cell,
        (∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true ↔ x ∈ L) →
        (exploration R ov fuel).processed.length ≤ 1 + 4 * L.length ∧
          (1 + 4 * L.length ≤ fuel → (exploration R ov fuel).queue = [])) ∧
      ((exploration R ov fuel).queue = [] →
        (∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true ↔
          x ∈ (exploration R ov fuel).positives) ∧
        ∀ x ∈ (exploration R ov fuel).positives, ∀ d : Side,
          neighbour x d ∈ (exploration R ov fuel).positives ∨ neighbour x d ∈ (exploration R ov fuel).negatives) :=
  exploration_correct_at_return blank blank_blockAligned j R ov hR hov fuel


/-! ## The frontier theorem (item 5) -/

/-- **The frontier theorem, strongest form.** If the execution under `ov` completes, every authentic return
realising the same R — any block-aligned start, any index — whose visitedness oracle agrees with the finite
transcript has exactly the visited set E. Its completeness comes from its own authenticity and connectivity. -/
theorem frontier_complete_of (σ₀' : SymbolField) (hb' : BlockAligned σ₀') (i' : Nat) (R : StoredArcState)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) (hc : (exploration R ov fuel).queue = [])
    (hR' : RealisesArcs R σ₀' i') (hov' : VisOracleCorrect σ₀' hb' i' R.erase ov')
    (hagree : ∀ q ∈ (exploration R ov fuel).transcript, q.AgreesWith R ov') :
    ∀ x : Cell, (W σ₀' (returnTime σ₀' hb'.finiteRotorSupport i')).visited x = true ↔
      x ∈ (exploration R ov fuel).positives := by
  have he := exploration_det R ov ov' fuel hagree
  have hc' : (exploration R ov' fuel).queue = [] := by
    rw [he]
    exact hc
  have h := exploration_complete_of σ₀' hb' i' R ov' hR' hov' fuel hc'
  rw [he] at h
  exact h

/-- **The frontier theorem.** The first execution completes at an authentic return (σ₀, i); every other authentic
return (σ₀', i') realising the same R whose oracle agrees on that finite transcript has exactly the visited set E,
and so the same visited set as the first. -/
theorem frontier_complete (σ₀ σ₀' : SymbolField) (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀') (i i' : Nat)
    (R : StoredArcState) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat)
    (hR : RealisesArcs R σ₀ i) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (hc : (exploration R ov fuel).queue = []) (hR' : RealisesArcs R σ₀' i')
    (hov' : VisOracleCorrect σ₀' hb' i' R.erase ov')
    (hagree : ∀ q ∈ (exploration R ov fuel).transcript, q.AgreesWith R ov') :
    (∀ x : Cell, (W σ₀' (returnTime σ₀' hb'.finiteRotorSupport i')).visited x = true ↔
        x ∈ (exploration R ov fuel).positives) ∧
      ∀ x : Cell, (W σ₀' (returnTime σ₀' hb'.finiteRotorSupport i')).visited x = true ↔
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited x = true := by
  have h' := frontier_complete_of σ₀' hb' i' R ov ov' fuel hc hR' hov' hagree
  have h := exploration_complete_of σ₀ hb i R ov hR hov fuel hc
  exact ⟨h', fun x => (h' x).trans (h x).symm⟩

/-- **The frontier theorem on the blank trajectory**, two blank returns j and j'. -/
theorem frontier_complete_blank (j j' : Nat) (R : StoredArcState) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (fuel : Nat) (hR : RealisesArcs R blank j) (hov : VisOracleCorrect blank blank_blockAligned j R.erase ov)
    (hc : (exploration R ov fuel).queue = []) (hR' : RealisesArcs R blank j')
    (hov' : VisOracleCorrect blank blank_blockAligned j' R.erase ov')
    (hagree : ∀ q ∈ (exploration R ov fuel).transcript, q.AgreesWith R ov') :
    (∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j')).visited x = true ↔
        x ∈ (exploration R ov fuel).positives) ∧
      ∀ x : Cell, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j')).visited x = true ↔
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport j)).visited x = true :=
  frontier_complete blank blank blank_blockAligned blank_blockAligned j j' R ov ov' fuel hR hov hc hR' hov' hagree

end TurmiteLean.Parity
