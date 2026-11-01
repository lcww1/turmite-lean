import TurmiteLean.Parity.ChainDeterminism

/-!
# Absolute-history correctness of a chain's oracles and the timestamp reconciliation through its levels

The chain definitions of `AdapterChains.lean` contain no start, return index or history. This module states, as
SEPARATE hypotheses, how the records of a chain sit on ONE original trajectory: `ChainRealisesBelow σ₀ i R₀ Rs`
says that every NON-terminal record realises its return — R₀ at T_i, R₁ at T_{i+2}, …, R_{k−1} at T_{i+2(k−1)}
(`chainRealisesBelow_iff`); `ChainRealises` adds the terminal record R_k at T_{i+2k} (`chainRealises_iff`). Every
index is absolute and every statement uses the ORIGINAL σ₀ and its ORIGINAL visited history
(`W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)`): nothing is restarted, and no visitedness or crossing count is
reset at an intermediate return.

* **Terminal-oracle correctness at T_{i+2k}** (`chainRotor_correct`, `chainVis_correct`): from
  `ChainRealisesBelow` and the correctness of the ORIGINAL oracles at T_i — the terminal record's own realisation
  is NOT needed, because each reviewed adapter is correct for ANY new record once the record below it realises
  its return (`rotorAdapter_correct`, `visAdapter_correct`). Every intermediate level's oracles are correct at
  their own index (`chainLevel_rotor_correct`, `chainLevel_vis_correct`), and the finite evaluator returns the
  actual values (`chainEvalRequest_correct`, `chainEvalRequests_correct`).
* **Terminal logical answers versus original-oracle answers.** A terminal logical answer that carries the
  terminal oracles' own value (the explicit provenance premise) is the T_{i+2k} value (`chainLogical_timestamps`,
  `chainLogicalEvents_timestamps`). A question that reaches the root carries an original-oracle answer, which is
  the T_i value and — through every level it traversed — the T_{i+2j} value for every j ≤ k
  (`chainUnderlying_timestamps`, `chainUnderlying_timestamps_link`, `chainUnderlyingEvents_timestamps`): its
  cell lies outside the domain of every level it traversed (`chainUnderlying_passes`), so the untouchedness
  identity (rotor, `chainUntouched_rotor`) and the two-lap visitedness identity (`visited_twoLap_offDomain`,
  `chainUntouched_visited`) relabel the answer one level at a time; no T_i answer is relabelled without these
  identities. A question answered internally by a record needs no root question at all and is still correct at
  T_{i+2k} (`chainLogical_internal_rotor`, `chainLogical_internal_vis`).
* These are statements about ORACLE answers only. Parity inputs of an event list pass through the translation
  unchanged (`chainUnderlyingEvents_inputs`): preparation zeros remain bookkeeping, and residual parity
  coordinates still need their own schedule-scoped correctness premises (`CompCorrect`) at their own return
  index — nothing here supplies them.

The generic theorems of this module ASSUME correctly timed records (`ChainRealisesBelow`); the authentic
second hand-off (`SecondHandoff.lean`) derives them from an actual two-stage run. No iteration of the pipeline,
automatic completion, stored-state autonomy or fixed-domain closure is claimed.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Realisation hypotheses of a chain, kept separate from the chain -/

/-- **The realisation hypotheses of a chain's NON-terminal records** on one original trajectory: R₀ realises T_i,
R₁ realises T_{i+2}, …, the last non-terminal record realises T_{i+2(k−1)}. The terminal record is not constrained. -/
def ChainRealisesBelow (σ₀ : SymbolField) : Nat → StoredArcState → List StoredArcState → Prop
  | _, _, [] => True
  | i, R₀, R₁ :: rest => RealisesArcs R₀ σ₀ i ∧ ChainRealisesBelow σ₀ (i + 2) R₁ rest

/-- **Every record of the chain realises its return**, the terminal record R_k at T_{i+2k} included. -/
def ChainRealises (σ₀ : SymbolField) (i : Nat) (R₀ : StoredArcState) (Rs : List StoredArcState) : Prop :=
  ChainRealisesBelow σ₀ i R₀ Rs ∧ RealisesArcs (chainRecord R₀ Rs) σ₀ (i + 2 * Rs.length)

section Realisation
variable (σ₀ : SymbolField)

theorem chainRealisesBelow_nil (i : Nat) (R₀ : StoredArcState) : ChainRealisesBelow σ₀ i R₀ [] := trivial

theorem chainRealisesBelow_cons (i : Nat) (R₀ R₁ : StoredArcState) (rest : List StoredArcState) :
    ChainRealisesBelow σ₀ i R₀ (R₁ :: rest) ↔ RealisesArcs R₀ σ₀ i ∧ ChainRealisesBelow σ₀ (i + 2) R₁ rest := Iff.rfl

/-- **Depth one needs only the original record.** -/
theorem chainRealisesBelow_single (i : Nat) (R₀ R₁ : StoredArcState) :
    ChainRealisesBelow σ₀ i R₀ [R₁] ↔ RealisesArcs R₀ σ₀ i :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- **Depth two needs the original record at T_i and the intermediate record at T_{i+2}.** -/
theorem chainRealisesBelow_pair (i : Nat) (R₀ R₁ R₂ : StoredArcState) :
    ChainRealisesBelow σ₀ i R₀ [R₁, R₂] ↔ RealisesArcs R₀ σ₀ i ∧ RealisesArcs R₁ σ₀ (i + 2) :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, trivial⟩⟩

/-- `ChainRealisesBelow` is exactly: level j realises T_{i+2j} for every non-terminal level j. -/
theorem chainRealisesBelow_iff : ∀ (Rs : List StoredArcState) (i : Nat) (R₀ : StoredArcState),
    ChainRealisesBelow σ₀ i R₀ Rs ↔ ∀ j < Rs.length, RealisesArcs (chainLevel R₀ Rs j) σ₀ (i + 2 * j) := by
  intro Rs
  induction Rs with
  | nil => intro i R₀; exact ⟨fun _ j hj => absurd hj (Nat.not_lt_zero j), fun _ => trivial⟩
  | cons R₁ rest ih =>
    intro i R₀
    constructor
    · intro hc j hj
      cases j with
      | zero => exact hc.1
      | succ j' =>
        have e : i + 2 * (j' + 1) = i + 2 + 2 * j' := by omega
        rw [e]
        exact (ih (i + 2) R₁).mp hc.2 j' (by rw [List.length_cons] at hj; omega)
    · intro hall
      refine ⟨hall 0 (by rw [List.length_cons]; omega), (ih (i + 2) R₁).mpr ?_⟩
      intro j hj
      have e : i + 2 + 2 * j = i + 2 * (j + 1) := by omega
      rw [e]
      exact hall (j + 1) (by rw [List.length_cons]; omega)

/-- The realisation hypotheses of a concatenated chain split at the junction record, at its absolute index. -/
theorem chainRealisesBelow_append : ∀ (c₁ c₂ : List StoredArcState) (i : Nat) (R₀ : StoredArcState),
    ChainRealisesBelow σ₀ i R₀ (c₁ ++ c₂) ↔
      ChainRealisesBelow σ₀ i R₀ c₁ ∧ ChainRealisesBelow σ₀ (i + 2 * c₁.length) (chainRecord R₀ c₁) c₂ := by
  intro c₁ c₂
  induction c₁ with
  | nil => intro i R₀; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons R₁ rest ih =>
    intro i R₀
    have e : i + 2 * (R₁ :: rest).length = i + 2 + 2 * rest.length := by rw [List.length_cons]; omega
    rw [e]
    constructor
    · intro hc
      obtain ⟨h1, h2⟩ := (ih (i + 2) R₁).mp hc.2
      exact ⟨⟨hc.1, h1⟩, h2⟩
    · intro hc
      exact ⟨hc.1.1, (ih (i + 2) R₁).mpr ⟨hc.1.2, hc.2⟩⟩

/-- `ChainRealises` is exactly: level j realises T_{i+2j} for every level j ≤ k, the terminal included. -/
theorem chainRealises_iff (i : Nat) (R₀ : StoredArcState) (Rs : List StoredArcState) :
    ChainRealises σ₀ i R₀ Rs ↔ ∀ j ≤ Rs.length, RealisesArcs (chainLevel R₀ Rs j) σ₀ (i + 2 * j) := by
  unfold ChainRealises
  rw [chainRealisesBelow_iff]
  constructor
  · intro hc j hj
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · exact hc.1 j hlt
    · rw [heq, chainLevel_length]
      exact hc.2
  · intro hall
    refine ⟨fun j hj => hall j (Nat.le_of_lt hj), ?_⟩
    have ht := hall Rs.length (Nat.le_refl _)
    rw [chainLevel_length] at ht
    exact ht

theorem chainRealises_pair (i : Nat) (R₀ R₁ R₂ : StoredArcState) :
    ChainRealises σ₀ i R₀ [R₁, R₂] ↔
      RealisesArcs R₀ σ₀ i ∧ RealisesArcs R₁ σ₀ (i + 2) ∧ RealisesArcs R₂ σ₀ (i + 4) :=
  ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, trivial⟩, h.2.2⟩⟩

end Realisation

/-! ## Correctness of the terminal and intermediate oracles at their absolute returns -/

section Correctness
variable {σ₀ : SymbolField}

/-- **The terminal rotor oracle is correct at T_{i+2k}**, from the realisation of the NON-terminal records and the
correctness of the original rotor oracle at T_i. -/
theorem chainRotor_correct (hb : BlockAligned σ₀) : ∀ (Rs : List StoredArcState) (i : Nat) (R₀ : StoredArcState)
    (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor), ChainRealisesBelow σ₀ i R₀ Rs → RotorOracleCorrect σ₀ hb i R₀ o₀ →
    RotorOracleCorrect σ₀ hb (i + 2 * Rs.length) (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) := by
  intro Rs
  induction Rs with
  | nil => intro i R₀ o₀ _ ho; exact ho
  | cons R₁ rest ih =>
    intro i R₀ o₀ hc ho
    have e : i + 2 * (R₁ :: rest).length = i + 2 + 2 * rest.length := by rw [List.length_cons]; omega
    rw [e]
    exact ih (i + 2) R₁ (rotorAdapter R₀ o₀ R₁) hc.2 (rotorAdapter_correct hc.1 hb o₀ ho R₁)

/-- **The terminal visitedness oracle is correct at T_{i+2k}**, from the realisation of the NON-terminal records
and the correctness of the original visitedness oracle at T_i — the original visited history, never reset. -/
theorem chainVis_correct (hb : BlockAligned σ₀) : ∀ (Rs : List StoredArcState) (i : Nat) (R₀ : StoredArcState)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool), ChainRealisesBelow σ₀ i R₀ Rs →
    VisOracleCorrect σ₀ hb i R₀.erase ov₀ →
    VisOracleCorrect σ₀ hb (i + 2 * Rs.length) (chainRecord R₀ Rs).erase (chainVis R₀ ov₀ Rs) := by
  intro Rs
  induction Rs with
  | nil => intro i R₀ ov₀ _ hov; exact hov
  | cons R₁ rest ih =>
    intro i R₀ ov₀ hc hov
    have e : i + 2 * (R₁ :: rest).length = i + 2 + 2 * rest.length := by rw [List.length_cons]; omega
    rw [e]
    exact ih (i + 2) R₁ (visAdapter R₀ ov₀ R₁) hc.2 (visAdapter_correct hc.1 hb ov₀ hov R₁)

/-- **Every intermediate level's rotor oracle is correct at its own absolute return** T_{i+2j}. -/
theorem chainLevel_rotor_correct (hb : BlockAligned σ₀) (Rs : List StoredArcState) (i : Nat) (R₀ : StoredArcState)
    (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor) (hc : ChainRealisesBelow σ₀ i R₀ Rs)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o₀) (j : Nat) (hj : j ≤ Rs.length) :
    RotorOracleCorrect σ₀ hb (i + 2 * j) (chainLevel R₀ Rs j) (chainRotor R₀ o₀ (Rs.take j)) := by
  have hc' : ChainRealisesBelow σ₀ i R₀ (Rs.take j) := by
    rw [← List.take_append_drop j Rs] at hc
    exact ((chainRealisesBelow_append σ₀ _ _ i R₀).mp hc).1
  have hlen : (Rs.take j).length = j := by rw [List.length_take]; omega
  have hcor := chainRotor_correct hb (Rs.take j) i R₀ o₀ hc' ho
  rw [hlen] at hcor
  exact hcor

theorem chainLevel_vis_correct (hb : BlockAligned σ₀) (Rs : List StoredArcState) (i : Nat) (R₀ : StoredArcState)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (hc : ChainRealisesBelow σ₀ i R₀ Rs)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov₀) (j : Nat) (hj : j ≤ Rs.length) :
    VisOracleCorrect σ₀ hb (i + 2 * j) (chainLevel R₀ Rs j).erase (chainVis R₀ ov₀ (Rs.take j)) := by
  have hc' : ChainRealisesBelow σ₀ i R₀ (Rs.take j) := by
    rw [← List.take_append_drop j Rs] at hc
    exact ((chainRealisesBelow_append σ₀ _ _ i R₀).mp hc).1
  have hlen : (Rs.take j).length = j := by rw [List.length_take]; omega
  have hcor := chainVis_correct hb (Rs.take j) i R₀ ov₀ hc' hov
  rw [hlen] at hcor
  exact hcor

/-- **The finite evaluator returns actual values**: every value of a terminal request is its T_{i+2k} value. -/
theorem chainEvalRequest_correct (hb : BlockAligned σ₀) (Rs : List StoredArcState) (i : Nat) (R₀ : StoredArcState)
    (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor) (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hc : ChainRealisesBelow σ₀ i R₀ Rs) (ho : RotorOracleCorrect σ₀ hb i R₀ o₀)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov₀) (r : OracleRequest (chainRecord R₀ Rs)) :
    chainEvalRequest R₀ o₀ ov₀ Rs r = r.actual σ₀ hb (i + 2 * Rs.length) := by
  cases r with
  | rotor c => exact congrArg OracleAnswer.rotor (chainRotor_correct hb Rs i R₀ o₀ hc ho c)
  | vis u => exact congrArg OracleAnswer.vis (chainVis_correct hb Rs i R₀ ov₀ hc hov u)

theorem chainEvalRequests_correct (hb : BlockAligned σ₀) (Rs : List StoredArcState) (i : Nat) (R₀ : StoredArcState)
    (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor) (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hc : ChainRealisesBelow σ₀ i R₀ Rs) (ho : RotorOracleCorrect σ₀ hb i R₀ o₀)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov₀) (rs : List (OracleRequest (chainRecord R₀ Rs))) :
    (chainEvalRequests R₀ o₀ ov₀ Rs rs).1 = rs.map (OracleRequest.actual σ₀ hb (i + 2 * Rs.length)) := by
  rw [chainEvalRequests_fst]
  exact List.map_congr_left (fun r _ => chainEvalRequest_correct hb Rs i R₀ o₀ ov₀ hc ho hov r)

end Correctness

/-! ## Terminal logical answers -/

section Logical
variable {σ₀ : SymbolField}

/-- **Terminal logical answers are T_{i+2k} values**, provided each records the terminal oracles' own value (the
explicit provenance premise) — the realisation of the non-terminal records and the original oracles' correctness
at T_i suffice. -/
theorem chainLogical_timestamps (hb : BlockAligned σ₀) (Rs : List StoredArcState) (i : Nat) (R₀ : StoredArcState)
    (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor) (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hc : ChainRealisesBelow σ₀ i R₀ Rs) (ho : RotorOracleCorrect σ₀ hb i R₀ o₀)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov₀) (ts : List Query) (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ Rs))
    (hprov : ∀ q ∈ ts, q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs)) :
    ∀ q ∈ ts, (∃ x r, q = .rotor x r ∧ ¬ (chainRecord R₀ Rs).Material x ∧
        r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * Rs.length))).symbols x)) ∨
      (∃ u b, q = .vis u b ∧ ¬ (chainRecord R₀ Rs).erase.NDom u ∧
        b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * Rs.length))).visited u) := by
  intro q hq
  have hl := h q hq
  have hp := hprov q hq
  cases q with
  | rotor x r =>
    exact Or.inl ⟨x, r, rfl, hl, (hp hl).symm.trans (chainRotor_correct hb Rs i R₀ o₀ hc ho ⟨x, hl⟩)⟩
  | vis u b =>
    exact Or.inr ⟨u, b, rfl, hl, (hp hl).symm.trans (chainVis_correct hb Rs i R₀ ov₀ hc hov ⟨u, hl⟩)⟩

/-- The event-list form: every recorded terminal question with the terminal oracles' own answer carries the
T_{i+2k} value. -/
theorem chainLogicalEvents_timestamps (hb : BlockAligned σ₀) (Rs : List StoredArcState) (i : Nat)
    (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor) (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hc : ChainRealisesBelow σ₀ i R₀ Rs) (ho : RotorOracleCorrect σ₀ hb i R₀ o₀)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov₀) (evs : List Event)
    (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs))
    (hprov : ∀ q, Event.query q ∈ evs → q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs)) :
    ∀ q, Event.query q ∈ evs →
      (∃ x r, q = .rotor x r ∧ ¬ (chainRecord R₀ Rs).Material x ∧
        r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * Rs.length))).symbols x)) ∨
      (∃ u b, q = .vis u b ∧ ¬ (chainRecord R₀ Rs).erase.NDom u ∧
        b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * Rs.length))).visited u) :=
  fun q hq => chainLogical_timestamps hb Rs i R₀ o₀ ov₀ hc ho hov (eventQueries evs) (eventQueries_lawful _ evs h)
    (fun q' hq' => hprov q' ((mem_eventQueries evs q').mp hq')) q ((mem_eventQueries evs q).mpr hq)

end Logical

/-! ## Root answers: the reconciliation through every level traversed -/

section Reconciliation
variable {σ₀ : SymbolField}

/-- **The two-lap visitedness identity, oracle-free**: at a cell off the forced cells and outside dom(N) of a
record realising T_i, the visited flag at T_{i+2} is the flag at T_i (the original history, never reset). -/
theorem visited_twoLap_offDomain {R : StoredArcState} {i : Nat} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (u : Cell) (hf : ¬ ForcedVisited R u) (hn : ¬ R.erase.NDom u) :
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u := by
  have hov : VisOracleCorrect σ₀ hb i R.erase (fun u => (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u.val) :=
    fun _ => rfl
  calc (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u
      = visited2 R (fun u => (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u.val) u :=
        (visited2_correct hR hb _ hov u).symm
    _ = visitedLookup R.erase (fun u => (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u.val) u :=
        visited2_not_forced R _ u hf
    _ = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u := visitedLookup_oracle R.erase _ u hn

/-- **Untouched through the chain (rotor)**: a cell outside the material of every non-terminal record keeps its
T_i rotor at every return T_{i+2j}, j ≤ k — one untouchedness identity per level. -/
theorem chainUntouched_rotor : ∀ (Rs : List StoredArcState) (i : Nat) (R₀ : StoredArcState) (x : Cell),
    ChainRealisesBelow σ₀ i R₀ Rs → (∀ j < Rs.length, ¬ (chainLevel R₀ Rs j).Material x) →
    ∀ j ≤ Rs.length, rotorOf (lapIter (i + 2 * j) σ₀ x) = rotorOf (lapIter i σ₀ x) := by
  intro Rs
  induction Rs with
  | nil =>
    intro i R₀ x _ _ j hj
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    rfl
  | cons R₁ rest ih =>
    intro i R₀ x hc hx j hj
    have h0 : ¬ R₀.Material x := hx 0 (by rw [List.length_cons]; omega)
    have hu := (hc.1.rotor_offMaterial x h0).2.1
    cases j with
    | zero => rfl
    | succ j' =>
      have hx' : ∀ j < rest.length, ¬ (chainLevel R₁ rest j).Material x :=
        fun j hj' => hx (j + 1) (by rw [List.length_cons]; omega)
      have hrest := ih (i + 2) R₁ x hc.2 hx' j' (by rw [List.length_cons] at hj; omega)
      have e : i + 2 * (j' + 1) = i + 2 + 2 * j' := by omega
      rw [e, hrest, hu]

/-- **Untouched through the chain (visitedness)**: a cell off the forced cells and outside dom(N) of every
non-terminal record keeps its T_i visited flag at every return T_{i+2j}, j ≤ k — one two-lap identity per level. -/
theorem chainUntouched_visited (hb : BlockAligned σ₀) : ∀ (Rs : List StoredArcState) (i : Nat) (R₀ : StoredArcState)
    (u : Cell), ChainRealisesBelow σ₀ i R₀ Rs →
    (∀ j < Rs.length, ¬ (chainLevel R₀ Rs j).erase.NDom u ∧ ¬ ForcedVisited (chainLevel R₀ Rs j) u) →
    ∀ j ≤ Rs.length, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * j))).visited u =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u := by
  intro Rs
  induction Rs with
  | nil =>
    intro i R₀ u _ _ j hj
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    rfl
  | cons R₁ rest ih =>
    intro i R₀ u hc hu j hj
    have h0 := hu 0 (by rw [List.length_cons]; omega)
    have htwo := visited_twoLap_offDomain hc.1 hb u h0.2 h0.1
    cases j with
    | zero => rfl
    | succ j' =>
      have hu' : ∀ j < rest.length, ¬ (chainLevel R₁ rest j).erase.NDom u ∧ ¬ ForcedVisited (chainLevel R₁ rest j) u :=
        fun j hj' => hu (j + 1) (by rw [List.length_cons]; omega)
      have hrest := ih (i + 2) R₁ u hc.2 hu' j' (by rw [List.length_cons] at hj; omega)
      have e : i + 2 * (j' + 1) = i + 2 + 2 * j' := by omega
      rw [e, hrest, htwo]

/-- **Timestamp reconciliation of the root footprint through every level traversed.** Every question sent to
the original oracles (whose answers are the original oracles' own, premise `hroot`) is either a rotor question at
a cell outside the material of every record of the chain whose answer is the rotor at EVERY return T_{i+2j},
j ≤ k — T_i first, the original oracle's contract — or a visitedness question at a cell outside dom(N) and off
the forced cells of every non-terminal record, outside the terminal dom(N), whose answer is the visited flag at
every return T_{i+2j}, j ≤ k. Needs only the realisation of the non-terminal records. -/
theorem chainUnderlying_timestamps (hb : BlockAligned σ₀) (Rs : List StoredArcState) (i : Nat) (R₀ : StoredArcState)
    (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor) (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hc : ChainRealisesBelow σ₀ i R₀ Rs) (ho : RotorOracleCorrect σ₀ hb i R₀ o₀)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov₀) (ts : List Query) (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ Rs))
    (hroot : ∀ q ∈ chainUnderlying R₀ o₀ ov₀ Rs ts h, q.AgreesWith R₀ o₀ ov₀) :
    ∀ q' ∈ chainUnderlying R₀ o₀ ov₀ Rs ts h,
      (∃ x r, q' = .rotor x r ∧ (∀ j ≤ Rs.length, ¬ (chainLevel R₀ Rs j).Material x) ∧
        ∀ j ≤ Rs.length, r = rotorOf (lapIter (i + 2 * j) σ₀ x)) ∨
      (∃ u v, q' = .vis u v ∧
        (∀ j < Rs.length, ¬ (chainLevel R₀ Rs j).erase.NDom u ∧ ¬ ForcedVisited (chainLevel R₀ Rs j) u) ∧
        ¬ (chainRecord R₀ Rs).erase.NDom u ∧
        ∀ j ≤ Rs.length, v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * j))).visited u) := by
  intro q' hq'
  have hl := chainUnderlying_lawful R₀ o₀ ov₀ Rs ts h q' hq'
  have hag := hroot q' hq'
  obtain ⟨q, _, hshape⟩ := chainUnderlying_passes R₀ o₀ ov₀ Rs ts h q' hq'
  rcases hshape with ⟨x, r, r', _, rfl, hx⟩ | ⟨u, b, b', _, rfl, hu, hterm⟩
  · left
    refine ⟨x, r', rfl, hx, ?_⟩
    intro j hj
    have hr0 : r' = rotorOf (lapIter i σ₀ x) := by
      rw [← (hag hl), ho ⟨x, hl⟩, W_returnTime_symbols σ₀ hb i]
    rw [hr0]
    exact (chainUntouched_rotor Rs i R₀ x hc (fun j' hj' => hx j' (Nat.le_of_lt hj')) j hj).symm
  · right
    refine ⟨u, b', rfl, hu, hterm, ?_⟩
    intro j hj
    have hv0 : b' = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u := by
      rw [← (hag hl)]
      exact hov ⟨u, hl⟩
    rw [hv0]
    exact (chainUntouched_visited hb Rs i R₀ u hc hu j hj).symm

/-- **The reconciliation at positive depth needs no provenance premise**: every root question of a chain with at
least one link was asked by an adapter and carries the original oracle's own answer. -/
theorem chainUnderlying_timestamps_link (hb : BlockAligned σ₀) (R₁ : StoredArcState) (rest : List StoredArcState)
    (i : Nat) (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (hc : ChainRealisesBelow σ₀ i R₀ (R₁ :: rest))
    (ho : RotorOracleCorrect σ₀ hb i R₀ o₀) (hov : VisOracleCorrect σ₀ hb i R₀.erase ov₀) (ts : List Query)
    (h : ∀ q ∈ ts, q.Lawful (chainRecord R₀ (R₁ :: rest))) :
    ∀ q' ∈ chainUnderlying R₀ o₀ ov₀ (R₁ :: rest) ts h,
      (∃ x r, q' = .rotor x r ∧ (∀ j ≤ (R₁ :: rest).length, ¬ (chainLevel R₀ (R₁ :: rest) j).Material x) ∧
        ∀ j ≤ (R₁ :: rest).length, r = rotorOf (lapIter (i + 2 * j) σ₀ x)) ∨
      (∃ u v, q' = .vis u v ∧
        (∀ j < (R₁ :: rest).length, ¬ (chainLevel R₀ (R₁ :: rest) j).erase.NDom u ∧
          ¬ ForcedVisited (chainLevel R₀ (R₁ :: rest) j) u) ∧
        ¬ (chainRecord R₀ (R₁ :: rest)).erase.NDom u ∧
        ∀ j ≤ (R₁ :: rest).length, v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * j))).visited u) :=
  chainUnderlying_timestamps hb (R₁ :: rest) i R₀ o₀ ov₀ hc ho hov ts h (chainUnderlying_agrees_root R₀ o₀ ov₀ R₁ rest ts h)

/-- The event-list form of the reconciliation: every query event of the translated event list. -/
theorem chainUnderlyingEvents_timestamps (hb : BlockAligned σ₀) (Rs : List StoredArcState) (i : Nat)
    (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor) (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hc : ChainRealisesBelow σ₀ i R₀ Rs) (ho : RotorOracleCorrect σ₀ hb i R₀ o₀)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov₀) (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs))
    (hroot : ∀ q, Event.query q ∈ chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h → q.AgreesWith R₀ o₀ ov₀) :
    ∀ q', Event.query q' ∈ chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h →
      (∃ x r, q' = .rotor x r ∧ (∀ j ≤ Rs.length, ¬ (chainLevel R₀ Rs j).Material x) ∧
        ∀ j ≤ Rs.length, r = rotorOf (lapIter (i + 2 * j) σ₀ x)) ∨
      (∃ u v, q' = .vis u v ∧
        (∀ j < Rs.length, ¬ (chainLevel R₀ Rs j).erase.NDom u ∧ ¬ ForcedVisited (chainLevel R₀ Rs j) u) ∧
        ¬ (chainRecord R₀ Rs).erase.NDom u ∧
        ∀ j ≤ Rs.length, v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * j))).visited u) := by
  have e := eventQueries_chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h
  have hroot' : ∀ q ∈ chainUnderlying R₀ o₀ ov₀ Rs (eventQueries evs) (eventQueries_lawful _ evs h),
      q.AgreesWith R₀ o₀ ov₀ := by
    intro q hq
    rw [← e] at hq
    exact hroot q ((mem_eventQueries _ q).mp hq)
  intro q' hq'
  have hq'' : q' ∈ chainUnderlying R₀ o₀ ov₀ Rs (eventQueries evs) (eventQueries_lawful _ evs h) := by
    rw [← e]
    exact (mem_eventQueries _ q').mpr hq'
  exact chainUnderlying_timestamps hb Rs i R₀ o₀ ov₀ hc ho hov _ _ hroot' q' hq''

end Reconciliation

/-! ## Questions answered internally -/

section Internal
variable {σ₀ : SymbolField}

/-- **A question answered internally need not appear in the root footprint**: a terminal rotor query whose cell lies
in the material of a non-terminal level has an empty root translation, while its recorded logical answer (carrying
the terminal oracle's value) is the T_{i+2k} rotor. -/
theorem chainLogical_internal_rotor (hb : BlockAligned σ₀) (Rs : List StoredArcState) (i : Nat) (R₀ : StoredArcState)
    (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor) (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hc : ChainRealisesBelow σ₀ i R₀ Rs) (ho : RotorOracleCorrect σ₀ hb i R₀ o₀) (x : Cell) (r : Rotor)
    (h : ∀ q ∈ [Query.rotor x r], q.Lawful (chainRecord R₀ Rs))
    (hprov : (Query.rotor x r).AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs))
    (hint : ∃ j < Rs.length, (chainLevel R₀ Rs j).Material x) :
    chainUnderlying R₀ o₀ ov₀ Rs [.rotor x r] h = [] ∧
      r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * Rs.length))).symbols x) := by
  have hl : ¬ (chainRecord R₀ Rs).Material x := h _ List.mem_cons_self
  exact ⟨chainUnderlying_rotor_internal R₀ o₀ ov₀ Rs x r h hint,
    (hprov hl).symm.trans (chainRotor_correct hb Rs i R₀ o₀ hc ho ⟨x, hl⟩)⟩

/-- The visitedness counterpart: a terminal visitedness query forced or stored at a non-terminal level has an empty
root translation, while its recorded logical answer is the T_{i+2k} flag. -/
theorem chainLogical_internal_vis (hb : BlockAligned σ₀) (Rs : List StoredArcState) (i : Nat) (R₀ : StoredArcState)
    (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor) (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hc : ChainRealisesBelow σ₀ i R₀ Rs) (hov : VisOracleCorrect σ₀ hb i R₀.erase ov₀) (u : Cell) (b : Bool)
    (h : ∀ q ∈ [Query.vis u b], q.Lawful (chainRecord R₀ Rs))
    (hprov : (Query.vis u b).AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs))
    (hint : ∃ j < Rs.length, ForcedVisited (chainLevel R₀ Rs j) u ∨ (chainLevel R₀ Rs j).erase.NDom u) :
    chainUnderlying R₀ o₀ ov₀ Rs [.vis u b] h = [] ∧
      b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * Rs.length))).visited u := by
  have hl : ¬ (chainRecord R₀ Rs).erase.NDom u := h _ List.mem_cons_self
  exact ⟨chainUnderlying_vis_internal R₀ o₀ ov₀ Rs u b h hint,
    (hprov hl).symm.trans (chainVis_correct hb Rs i R₀ ov₀ hc hov ⟨u, hl⟩)⟩

end Internal

end TurmiteLean.Parity
