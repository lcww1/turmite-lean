import TurmiteLean.Parity.CompletionFold

/-!
# Provenance with an explicit external-input root, and conditional actual-history correctness of the
completed fold

`ProvX c₀ rs b k v` is a finite derivation that the label `v` for the key `k` is justified by the initial
cache `c₀` and the receipts of `rs` with index below `b`: an `initial` entry of `c₀`; a `root` — a receipt
whose raw trace returned `v` through a core anchor or E, with `k` on its recorded raw path; an `input` — a
receipt whose recorded parity input is the request `req` with the supplied answer `v`, with `k` on the
request's recorded path (an EXPLICIT external-input root carrying its request and answer, never disguised
as an anchor value); or a `hit` — a receipt whose raw trace returned `v` through a cache hit at `e'`, with
`k` on its raw path and the hit's label derived from the STRICTLY EARLIER receipts. `foldX_prov` proves a
derivation for every entry of the final cache and for every cache-hit value; `foldXFromEmpty_prov`: from the
empty cache every cached label derives from a core anchor, E or a recorded additional input, through strictly
earlier cache dependencies — no unexplained initial root (`ProvXE`). The general nonempty case terminates at
an explicitly identified initial entry, justified only under the initial cache's soundness.

**Conditional actual-history correctness.** Under the actual-return premises, valid supplied contexts, correct
restricted oracles, a sound initial cache AND the separately stated correctness premise for the answers
actually recorded (`AnswersCorrectOn` on the fold's emitted requests): every receipt's caches are sound
(`receiptsX_sound`), every derived label is the actual crossing parity of its key (`provX_history`), and every
returned label — raw or supplied — gives the receiving context's decision bit through its kind's `bitOf`
(`foldX_decisions_correct`, `foldXFromEmpty_decisions_correct`). `foldX_decisions_ext` combines whole-fold
determinism with soundness across two actual returns realising the same record, requiring agreement on the
first execution's complete recorded footprint, parity answers included. All caches and derivations live at
one fixed return T_i.
-/

namespace TurmiteLean.Parity
open Classical

/-- A receipt returned a value through a core anchor or E (a proved value). -/
def ReceiptX.rootValue (rc : ReceiptX) (v : Parity) : Prop :=
  (∃ w k', rc.result.raw.outcome = .foundCoreAnchor w k' v) ∨
    (∃ e, rc.result.raw.outcome = .foundDecisionAnchor e v)

/-- Provenance derivations relative to an initial cache and a receipt list, using receipts below a bound,
with an explicit external-input root. -/
inductive ProvX (c₀ : CurveCache) (rs : List ReceiptX) : Nat → LatticeHalfEdge → Parity → Prop
  | initial {b : Nat} {k : LatticeHalfEdge} {v : Parity} : (k, v) ∈ c₀.entries → ProvX c₀ rs b k v
  | root {b j : Nat} {rc : ReceiptX} {k : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.rootValue v → ProvX c₀ rs b k v
  | input {b j : Nat} {rc : ReceiptX} {req : ParityRequest} {k : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → rc.result.input = some (req, v) → k ∈ req.path → ProvX c₀ rs b k v
  | hit {b j : Nat} {rc : ReceiptX} {k e' : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .cacheHit e' v →
      ProvX c₀ rs j e' v → ProvX c₀ rs b k v

/-- Provenance derivations without an initial root. -/
inductive ProvXE (rs : List ReceiptX) : Nat → LatticeHalfEdge → Parity → Prop
  | root {b j : Nat} {rc : ReceiptX} {k : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.rootValue v → ProvXE rs b k v
  | input {b j : Nat} {rc : ReceiptX} {req : ParityRequest} {k : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → rc.result.input = some (req, v) → k ∈ req.path → ProvXE rs b k v
  | hit {b j : Nat} {rc : ReceiptX} {k e' : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .cacheHit e' v →
      ProvXE rs j e' v → ProvXE rs b k v

theorem ProvX.mono {c₀ : CurveCache} {rs : List ReceiptX} {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvX c₀ rs b k v) : ∀ b', b ≤ b' → ProvX c₀ rs b' k v := by
  induction h with
  | initial hk => intro b' _; exact ProvX.initial hk
  | @root b j rc k v hj hrc hk hroot => intro b' hb; exact ProvX.root (j := j) (by omega) hrc hk hroot
  | @input b j rc req k v hj hrc hin hk => intro b' hb; exact ProvX.input (j := j) (by omega) hrc hin hk
  | @hit b j rc k e' v hj hrc hk hhit hdep _ => intro b' hb; exact ProvX.hit (j := j) (by omega) hrc hk hhit hdep

/-- Shifting a derivation past a receipt. -/
theorem ProvX.shift {c c' : CurveCache} {rc : ReceiptX} {rs : List ReceiptX}
    (hc' : ∀ p ∈ c'.entries, ProvX c (rc :: rs) 1 p.1 p.2) {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvX c' rs b k v) : ProvX c (rc :: rs) (b + 1) k v := by
  induction h with
  | @initial b k v hk => exact ProvX.mono (hc' _ hk) (b + 1) (by omega)
  | @root b j rc k v hj hrc hk hroot =>
    exact ProvX.root (j := j + 1) (by omega) (by rw [List.getElem?_cons_succ]; exact hrc) hk hroot
  | @input b j rc req k v hj hrc hin hk =>
    exact ProvX.input (j := j + 1) (by omega) (by rw [List.getElem?_cons_succ]; exact hrc) hin hk
  | @hit b j rc k e' v hj hrc hk hhit _ ih =>
    exact ProvX.hit (j := j + 1) (by omega) (by rw [List.getElem?_cons_succ]; exact hrc) hk hhit ih

/-- From the empty cache no derivation uses an initial root. -/
theorem provX_of_empty {rs : List ReceiptX} {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvX CurveCache.empty rs b k v) : ProvXE rs b k v := by
  induction h with
  | initial hk => cases hk
  | @root b j rc k v hj hrc hk hroot => exact ProvXE.root (j := j) hj hrc hk hroot
  | @input b j rc req k v hj hrc hin hk => exact ProvXE.input (j := j) hj hrc hin hk
  | @hit b j rc k e' v hj hrc hk hhit _ ih => exact ProvXE.hit (j := j) hj hrc hk hhit ih

section Values
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
  (c : CurveCache) (fuel : Nat)

/-- A raw value is the step's value (no input was requested). -/
theorem traceCX_value_of_raw (v : Parity) (hv : (traceC R o ov ctx c fuel).outcome.value = some v) :
    (traceCX R o ov a ctx c fuel).value = some v := by
  have hne : (traceC R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor := by
    intro h
    rw [h] at hv
    cases hv
  rw [traceCX_value_open R o ov a ctx c fuel hne]
  exact hv

/-- A recorded input is the step's value. -/
theorem traceCX_value_of_input (req : ParityRequest) (v : Parity)
    (hin : (traceCX R o ov a ctx c fuel).input = some (req, v)) :
    (traceCX R o ov a ctx c fuel).value = some v := by
  unfold Completed.value
  rw [hin]

end Values

section Fold
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)

/-- A receipt without a value leaves its cache unchanged. -/
theorem receiptX_noValue_cache (items : List (DecisionContext × Nat)) (c : CurveCache) (rc : ReceiptX)
    (h : rc ∈ (foldX R o ov a items c).1) (hv : rc.result.value = none) : rc.result.cache = rc.cacheBefore := by
  have he := receiptX_exec R o ov a items c rc h
  rw [he] at hv ⊢
  have hne : (traceC R o ov rc.ctx rc.cacheBefore rc.fuel).outcome ≠ .closedWithoutAnchor := by
    intro hcl
    rw [traceCX_value_closed R o ov a rc.ctx rc.cacheBefore rc.fuel hcl] at hv
    cases hv
  rw [traceCX_cache_open R o ov a rc.ctx rc.cacheBefore rc.fuel hne]
  rw [traceCX_value_open R o ov a rc.ctx rc.cacheBefore rc.fuel hne] at hv
  exact cache_of_none R o ov rc.ctx (normalise R o rc.ctx.start) rc.cacheBefore rc.fuel
    (normalise R o rc.ctx.start) 0 [] hv

/-- The entries of the cache a completed step leaves are explained by the cache it received and the step
itself, at bound 1: an initial entry, a root, the step's recorded input, or a hit on a received entry. -/
theorem receiptX_explains (ctx : DecisionContext) (fuel : Nat) (c : CurveCache) (rs : List ReceiptX) :
    ∀ p ∈ (traceCX R o ov a ctx c fuel).cache.entries,
      ProvX c (⟨ctx, fuel, c, traceCX R o ov a ctx c fuel⟩ :: rs) 1 p.1 p.2 := by
  intro p hp
  have hidx : (⟨ctx, fuel, c, traceCX R o ov a ctx c fuel⟩ :: rs)[0]? =
      some ⟨ctx, fuel, c, traceCX R o ov a ctx c fuel⟩ := List.getElem?_cons_zero
  by_cases h : (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor
  · rw [traceCX_cache_closed R o ov a ctx c fuel h] at hp
    rcases (CurveCache.mem_insert_iff _ _ _ p).mp hp with ⟨hk, hv⟩ | h'
    · have hin := traceCX_input_closed R o ov a ctx c fuel h
      exact ProvX.input (j := 0) (by omega) hidx (by show (traceCX R o ov a ctx c fuel).input = _; rw [hv]; exact hin) hk
    · exact ProvX.initial h'
  · rw [traceCX_cache_open R o ov a ctx c fuel h] at hp
    rcases traceC_inserted_observed o ov ctx c fuel p hp with h' | ⟨hpath, hval⟩
    · exact ProvX.initial h'
    · have hraw : (⟨ctx, fuel, c, traceCX R o ov a ctx c fuel⟩ : ReceiptX).result.raw = traceC R o ov ctx c fuel :=
        traceCX_raw R o ov a ctx c fuel
      cases hout : (traceC R o ov ctx c fuel).outcome with
      | cacheHit e' v' =>
        rw [hout] at hval
        cases hval
        obtain ⟨_, _, _, hl⟩ := hit_state R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] e' p.2 hout
        refine ProvX.hit (j := 0) (by omega) hidx (by rw [hraw]; exact hpath) (by rw [hraw]; exact hout) ?_
        exact ProvX.initial (CurveCache.lookup_some_mem c e' p.2 hl)
      | foundCoreAnchor w k' v' =>
        rw [hout] at hval
        cases hval
        refine ProvX.root (j := 0) (by omega) hidx (by rw [hraw]; exact hpath) ?_
        exact Or.inl ⟨w, k', by rw [hraw]; exact hout⟩
      | foundDecisionAnchor e' v' =>
        rw [hout] at hval
        cases hval
        refine ProvX.root (j := 0) (by omega) hidx (by rw [hraw]; exact hpath) ?_
        exact Or.inr ⟨e', by rw [hraw]; exact hout⟩
      | closedWithoutAnchor => exact absurd hout h
      | exhausted e' s =>
        rw [hout] at hval
        cases hval

/-- **Provenance of the completed fold.** Every entry of the final cache, and every cache-hit value, has a
finite derivation from the initial cache and the receipts, cache hits depending on strictly earlier
receipts and supplied answers appearing as explicit input roots. -/
theorem foldX_prov : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (∀ p ∈ (foldX R o ov a items c).2.1.entries,
      ProvX c (foldX R o ov a items c).1 (foldX R o ov a items c).1.length p.1 p.2) ∧
    (∀ (j : Nat) (rc : ReceiptX), (foldX R o ov a items c).1[j]? = some rc →
      ∀ (e' : LatticeHalfEdge) (v : Parity), rc.result.raw.outcome = .cacheHit e' v →
        ProvX c (foldX R o ov a items c).1 j e' v) := by
  intro items
  induction items with
  | nil =>
    intro c
    refine ⟨fun p hp => ProvX.initial hp, ?_⟩
    intro j rc h
    have h' : ([] : List ReceiptX)[j]? = some rc := h
    rw [List.getElem?_nil] at h'
    cases h'
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    have hexp := receiptX_explains R o ov a ctx fuel c (foldX R o ov a rest (traceCX R o ov a ctx c fuel).cache).1
    obtain ⟨ih1, ih2⟩ := ih (traceCX R o ov a ctx c fuel).cache
    rw [foldX_cons]
    constructor
    · intro p hp
      rw [List.length_cons]
      exact ProvX.shift hexp (ih1 p hp)
    · intro j rc h e' v hhit
      cases j with
      | zero =>
        rw [List.getElem?_cons_zero] at h
        cases h
        simp only at hhit
        rw [traceCX_raw] at hhit
        obtain ⟨_, _, _, hl⟩ := hit_state R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] e' v hhit
        exact ProvX.initial (CurveCache.lookup_some_mem c e' v hl)
      | succ j =>
        rw [List.getElem?_cons_succ] at h
        exact ProvX.shift hexp (ih2 j rc h e' v hhit)

/-- **Empty-cache provenance.** From the empty cache every cached label derives from a core anchor, E or a
recorded additional input, through strictly earlier cache dependencies: no unexplained initial root. -/
theorem foldXFromEmpty_prov (items : List (DecisionContext × Nat)) :
    (∀ p ∈ (foldXFromEmpty R o ov a items).2.1.entries,
      ProvXE (foldXFromEmpty R o ov a items).1 (foldXFromEmpty R o ov a items).1.length p.1 p.2) ∧
    (∀ (j : Nat) (rc : ReceiptX), (foldXFromEmpty R o ov a items).1[j]? = some rc →
      ∀ (e' : LatticeHalfEdge) (v : Parity), rc.result.raw.outcome = .cacheHit e' v →
        ProvXE (foldXFromEmpty R o ov a items).1 j e' v) := by
  obtain ⟨h1, h2⟩ := foldX_prov R o ov a items CurveCache.empty
  exact ⟨fun p hp => provX_of_empty (h1 p hp), fun j rc h e' v hh => provX_of_empty (h2 j rc h e' v hh)⟩

/-- Every labelled entry added by the fold lies on a recorded raw path of a receipt whose value — raw or
supplied — is that label. -/
theorem foldX_entries_observed : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    ∀ p ∈ (foldX R o ov a items c).2.1.entries,
      p ∈ c.entries ∨ ∃ rc ∈ (foldX R o ov a items c).1,
        p.1 ∈ rc.result.raw.path ∧ rc.result.value = some p.2 := by
  intro items
  induction items with
  | nil => intro c p hp; exact Or.inl hp
  | cons x rest ih =>
    intro c p hp
    obtain ⟨ctx, fuel⟩ := x
    rw [foldX_cons] at hp ⊢
    rcases ih (traceCX R o ov a ctx c fuel).cache p hp with h | ⟨rc, hrc, hpath, hval⟩
    · rcases traceCX_inserted R o ov a ctx c fuel p h with h' | ⟨hpath, hval⟩
      · exact Or.inl h'
      · right
        refine ⟨⟨ctx, fuel, c, traceCX R o ov a ctx c fuel⟩, List.mem_cons_self .., ?_, hval⟩
        show p.1 ∈ (traceCX R o ov a ctx c fuel).raw.path
        rw [traceCX_raw]
        exact hpath
    · exact Or.inr ⟨rc, List.mem_cons_of_mem _ hrc, hpath, hval⟩

end Fold

/-! ## Conditional actual-history correctness -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **One completed step is sound** under the actual-return premises, a valid context, a sound initial cache
and the correctness premise for the answer it recorded (if any): the augmented cache is sound with entry
keys, and every returned label — raw or supplied — is the actual crossing parity of the starting other arc
with the correct decision bit. -/
theorem traceCX_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (c : CurveCache)
    (hc : CurveCache.Sound σ₀ hb i c) (hk : c.KeysEntry) (fuel : Nat)
    (ha : ∀ req v, (traceCX R o ov a ctx c fuel).input = some (req, v) → AnswerCorrect σ₀ hb i req v) :
    CurveCache.Sound σ₀ hb i (traceCX R o ov a ctx c fuel).cache ∧ (traceCX R o ov a ctx c fuel).cache.KeysEntry ∧
    ∀ v, (traceCX R o ov a ctx c fuel).value = some v →
      historyParity σ₀ hb i ctx.start = v ∧ decisionParity σ₀ i ctx = ctx.kind.bitOf v := by
  by_cases h : (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor
  · have hin := traceCX_input_closed R o ov a ctx c fuel h
    have hans : historyParity σ₀ hb i (normalise R o ctx.start) =
        a ⟨normalise R o ctx.start, (traceC R o ov ctx c fuel).path⟩ := ha _ _ hin
    have hstart : historyParity σ₀ hb i ctx.start =
        a ⟨normalise R o ctx.start, (traceC R o ov ctx c fuel).path⟩ := by
      rw [← normalise_label hR hb hi o ho ctx.start]
      exact hans
    refine ⟨?_, ?_, ?_⟩
    · rw [traceCX_cache_closed R o ov a ctx c fuel h]
      apply CurveCache.insert_sound hc
      intro k hk'
      rw [← hstart]
      exact (historyParity_connected σ₀ hb i hi (traceC_path_on_curve hR hb o ho ov ctx c fuel k hk').1).symm
    · rw [traceCX_cache_closed R o ov a ctx c fuel h]
      apply CurveCache.insert_keysEntry hk
      intro k hk'
      exact (traceC_path_on_curve hR hb o ho ov ctx c fuel k hk').2
    · intro v hval
      rw [traceCX_value_closed R o ov a ctx c fuel h] at hval
      cases hval
      refine ⟨hstart, ?_⟩
      rw [hv.decisionParity_eq hb hi, hstart]
  · obtain ⟨hc', hk'⟩ := traceC_cache_sound hR hb hi o ho ov hov ctx hv c hc hk fuel
    rw [traceCX_cache_open R o ov a ctx c fuel h]
    refine ⟨hc', hk', ?_⟩
    intro v hval
    rw [traceCX_value_open R o ov a ctx c fuel h] at hval
    exact ⟨traceC_value_sound hR hb hi o ho ov hov ctx hv c hc fuel v hval,
      traceC_decision hR hb hi o ho ov hov ctx hv c hc fuel v hval⟩

/-- **Receipts are sound** under the correctness premise for the answers the fold actually recorded. -/
theorem receiptsX_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) :
    ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (∀ x ∈ items, ValidContext σ₀ i x.1) →
    AnswersCorrectOn σ₀ hb i a (ReceiptX.requests (foldX R o ov a items c).1) →
    CurveCache.Sound σ₀ hb i c → c.KeysEntry →
    (∀ rc ∈ (foldX R o ov a items c).1,
      CurveCache.Sound σ₀ hb i rc.cacheBefore ∧ rc.cacheBefore.KeysEntry ∧ ValidContext σ₀ i rc.ctx ∧
      CurveCache.Sound σ₀ hb i rc.result.cache ∧
      ∀ v, rc.result.value = some v →
        historyParity σ₀ hb i rc.ctx.start = v ∧ decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v) ∧
    CurveCache.Sound σ₀ hb i (foldX R o ov a items c).2.1 ∧
    (foldX R o ov a items c).2.1.KeysEntry := by
  intro items
  induction items with
  | nil =>
    intro c _ _ hc hk
    exact ⟨fun rc h => (by cases h), hc, hk⟩
  | cons x rest ih =>
    intro c hvalid ha hc hk
    obtain ⟨ctx, fuel⟩ := x
    have hv : ValidContext σ₀ i ctx := hvalid (ctx, fuel) (List.mem_cons_self ..)
    have hrest : ∀ y ∈ rest, ValidContext σ₀ i y.1 := fun y hy => hvalid y (List.mem_cons_of_mem _ hy)
    rw [foldX_cons] at ha
    have ha' : AnswersCorrectOn σ₀ hb i a ((traceCX R o ov a ctx c fuel).requests ++
        ReceiptX.requests (foldX R o ov a rest (traceCX R o ov a ctx c fuel).cache).1) := ha
    obtain ⟨ha1, ha2⟩ := answersCorrectOn_append ha'
    have hstep : ∀ req v, (traceCX R o ov a ctx c fuel).input = some (req, v) → AnswerCorrect σ₀ hb i req v := by
      intro req v hin
      have hmem : req ∈ (traceCX R o ov a ctx c fuel).requests := (Completed.mem_requests _ req).mpr ⟨v, hin⟩
      have hcorr := ha1 req hmem
      obtain ⟨_, _, _, hveq⟩ := traceCX_input_some R o ov a ctx c fuel req v hin
      rw [hveq]
      exact hcorr
    obtain ⟨hc', hk', hval⟩ := traceCX_sound hR hb hi o ho ov hov a ctx hv c hc hk fuel hstep
    obtain ⟨ihr, ihs, ihk⟩ := ih (traceCX R o ov a ctx c fuel).cache hrest ha2 hc' hk'
    rw [foldX_cons]
    refine ⟨?_, ihs, ihk⟩
    intro rc h
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact ⟨hc, hk, hv, hc', hval⟩
    · exact ihr rc h

/-- **Every derived label is the actual crossing parity of its key**: an initial entry by the initial cache's
soundness; a root, an input or a hit by the soundness of the receipt that recorded the key. -/
theorem provX_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (ha : AnswersCorrectOn σ₀ hb i a (ReceiptX.requests (foldX R o ov a items c).1))
    (hc : CurveCache.Sound σ₀ hb i c) (hk : c.KeysEntry) {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvX c (foldX R o ov a items c).1 b k v) : historyParity σ₀ hb i k = v := by
  have hs := (receiptsX_sound hR hb hi o ho ov hov a items c hvalid ha hc hk).1
  have key : ∀ (rc : ReceiptX), rc ∈ (foldX R o ov a items c).1 → k ∈ rc.result.raw.path →
      rc.result.value = some v → historyParity σ₀ hb i k = v := by
    intro rc hrc hpath hval
    obtain ⟨_, _, _, _, hval'⟩ := hs rc hrc
    have hres := receiptX_exec R o ov a items c rc hrc
    rw [hres, traceCX_raw] at hpath
    have hcurve := (traceC_path_on_curve hR hb o ho ov rc.ctx rc.cacheBefore rc.fuel k hpath).1
    rw [← (hval' v hval).1]
    exact (historyParity_connected σ₀ hb i hi hcurve).symm
  induction h with
  | initial hk' => exact hc _ hk'
  | root hj hrc hpath hroot =>
    have hmem := mem_of_getElemOpt _ _ _ hrc
    have hres := receiptX_exec R o ov a items c _ hmem
    rcases hroot with ⟨w, k', hout⟩ | ⟨e', hout⟩
    · refine key _ hmem hpath ?_
      rw [hres] at hout ⊢
      rw [traceCX_raw] at hout
      exact traceCX_value_of_raw R o ov a _ _ _ _ (by rw [hout]; rfl)
    · refine key _ hmem hpath ?_
      rw [hres] at hout ⊢
      rw [traceCX_raw] at hout
      exact traceCX_value_of_raw R o ov a _ _ _ _ (by rw [hout]; rfl)
  | input hj hrc hin hpath =>
    have hmem := mem_of_getElemOpt _ _ _ hrc
    have hres := receiptX_exec R o ov a items c _ hmem
    rw [hres] at hin
    obtain ⟨_, _, hp, _⟩ := traceCX_input_some R o ov a _ _ _ _ _ hin
    refine key _ hmem ?_ ?_
    · rw [hres, traceCX_raw, ← hp]
      exact hpath
    · rw [hres]
      exact traceCX_value_of_input R o ov a _ _ _ _ _ hin
  | hit hj hrc hpath hhit _ _ =>
    have hmem := mem_of_getElemOpt _ _ _ hrc
    have hres := receiptX_exec R o ov a items c _ hmem
    refine key _ hmem hpath ?_
    rw [hres] at hhit ⊢
    rw [traceCX_raw] at hhit
    exact traceCX_value_of_raw R o ov a _ _ _ _ (by rw [hhit]; rfl)

/-- **Decision correctness of the completed fold**: every returned label — raw or supplied — gives the
receiving context's decision bit through its kind's `bitOf`, under the answer-correctness premise. -/
theorem foldX_decisions_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (ha : AnswersCorrectOn σ₀ hb i a (ReceiptX.requests (foldX R o ov a items c).1))
    (hc : CurveCache.Sound σ₀ hb i c) (hk : c.KeysEntry) :
    ∀ rc ∈ (foldX R o ov a items c).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v := by
  intro rc h v hv
  exact (((receiptsX_sound hR hb hi o ho ov hov a items c hvalid ha hc hk).1 rc h).2.2.2.2 v hv).2

/-- The empty-start form: no soundness of an initial cache is assumed. -/
theorem foldXFromEmpty_decisions_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (ha : AnswersCorrectOn σ₀ hb i a (ReceiptX.requests (foldXFromEmpty R o ov a items).1)) :
    ∀ rc ∈ (foldXFromEmpty R o ov a items).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v :=
  foldX_decisions_correct hR hb hi o ho ov hov a items CurveCache.empty hvalid ha
    (CurveCache.empty_sound σ₀ hb i) CurveCache.empty_keysEntry

/-- **Completion with correctness**: under adequate budgets and the answer-correctness premise, every supplied
context receives a value and that value is its correct decision bit. -/
theorem foldX_complete_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (ha : AnswersCorrectOn σ₀ hb i a (ReceiptX.requests (foldX R o ov a items c).1))
    (hc : CurveCache.Sound σ₀ hb i c) (hk : c.KeysEntry)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (foldX R o ov a items c).1, ∃ v, rc.result.value = some v ∧
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v := by
  intro rc h
  obtain ⟨v, hv⟩ := foldX_complete hR hb o ho ov a items c hbudget rc h
  exact ⟨v, hv, foldX_decisions_correct hR hb hi o ho ov hov a items c hvalid ha hc hk rc h v hv⟩

end Actual

/-- **Determinism combined with soundness.** Two actual returns realising the same record, the same supplied
contexts valid in both, both oracle pairs correct for their own return, each answer function correct on the
requests its own execution recorded, an initial cache sound for both, and agreement of the second oracle pair
and answer function on the first execution's complete recorded footprint (parity answers included): the two
executions are identical and every resolved decision is the same correct bit in both. -/
theorem foldX_decisions_ext {R : StoredArcState} {σ₀ σ₀' : SymbolField} {i i' : Nat}
    (hR : RealisesArcs R σ₀ i) (hR' : RealisesArcs R σ₀' i') (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (hi : i % 2 = 1) (hi' : i' % 2 = 1) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ho' : RotorOracleCorrect σ₀' hb' i' R o')
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (hov' : VisOracleCorrect σ₀' hb' i' R.erase ov') (a a' : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) (hvalid' : ∀ x ∈ items, ValidContext σ₀' i' x.1)
    (ha : AnswersCorrectOn σ₀ hb i a (ReceiptX.requests (foldX R o ov a items c).1))
    (ha' : AnswersCorrectOn σ₀' hb' i' a' (ReceiptX.requests (foldX R o' ov' a' items c).1))
    (hc : CurveCache.Sound σ₀ hb i c) (hc' : CurveCache.Sound σ₀' hb' i' c) (hk : c.KeysEntry)
    (hagree : ∀ ev ∈ (foldX R o ov a items c).2.2, ev.AgreesWith R o' ov' a') :
    foldX R o' ov' a' items c = foldX R o ov a items c ∧
    ∀ rc ∈ (foldX R o ov a items c).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v ∧ decisionParity σ₀' i' rc.ctx = rc.ctx.kind.bitOf v := by
  have hdet := foldX_det R o o' ov ov' a a' items c hagree
  refine ⟨hdet, ?_⟩
  intro rc h v hv
  refine ⟨foldX_decisions_correct hR hb hi o ho ov hov a items c hvalid ha hc hk rc h v hv, ?_⟩
  have h' : rc ∈ (foldX R o' ov' a' items c).1 := by rw [hdet]; exact h
  exact foldX_decisions_correct hR' hb' hi' o' ho' ov' hov' a' items c hvalid' ha' hc' hk rc h' v hv

end TurmiteLean.Parity
