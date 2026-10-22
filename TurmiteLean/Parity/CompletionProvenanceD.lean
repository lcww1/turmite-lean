import TurmiteLean.Parity.CompletionFoldD

/-!
# Provenance with core, E, D and external-answer roots, and conditional actual-history correctness of the
completed D-aware fold

`ProvDX c₀ rs b k v` is a finite derivation that the label `v` for the key `k` is justified by the initial
cache `c₀` and the receipts of `rs` with index below `b`: an `initial` entry of `c₀`; a `core` root — a
receipt whose raw trace returned `v` through a core anchor, with `k` on its recorded raw path; an `anchorE`
root — likewise through E; an `axis` root — a receipt whose raw trace returned through D at the recorded
state `e'` with the endpoint witness `w`, with `k` on its raw path, deriving the label ZERO (the root retains
the recorded state, its `AxisEnd` witness and the constant); an `input` — a receipt whose recorded parity
input is the request `req` with the supplied answer `v`, with `k` on the request's recorded path (an
EXPLICIT external-input root, never disguised as an anchor value); or a `hit` — a receipt whose raw trace
returned `v` through a cache hit at `e'`, with `k` on its raw path and the hit's label derived from the
STRICTLY EARLIER receipts. `foldDX_prov` proves a derivation for every entry of the final cache and for
every cache-hit value; `foldDXFromEmpty_prov`: from the empty cache every cached label derives from a core
anchor, E, D or a recorded additional input, through strictly earlier cache dependencies — no unexplained
initial root (`ProvDXE`). Insertions are restricted to recorded keys (`foldDX_entries_observed`): inspecting a
tile mate creates no key for an unrecorded state.

**Conditional actual-history correctness.** Under the actual-return premises (a realising stored record at
one fixed return, block alignment, initial reflection invariance for D soundness, an odd return where the
decision formulas or the parity-transfer lemmas require it, correct restricted oracles), valid supplied
contexts, a sound initial cache AND the separately stated correctness premise for the answers actually
recorded (`AnswersCorrectOn` on the fold's emitted requests): every receipt's caches are sound
(`receiptsDX_sound`), every derived label is the actual crossing parity of its key (`provDX_history`), and
every returned label — raw (D's 0 included) or supplied — gives the receiving context's decision bit through
its kind's `bitOf` (`foldDX_decisions_correct`, `foldDXFromEmpty_decisions_correct`); D's label zero follows
from the proved axis theorem, independently of external-answer correctness (`foldDX_axis_history`).
`foldDX_decisions_ext` combines whole-fold determinism with soundness across two actual returns realising the
same record. All caches and derivations live at one fixed return T_i.
-/

namespace TurmiteLean.Parity
open Classical

/-- Provenance derivations relative to an initial cache and a receipt list, using receipts below a bound,
with core, E, D and explicit external-input roots. -/
inductive ProvDX (c₀ : CurveCache) (rs : List ReceiptDX) : Nat → LatticeHalfEdge → Parity → Prop
  | initial {b : Nat} {k : LatticeHalfEdge} {v : Parity} : (k, v) ∈ c₀.entries → ProvDX c₀ rs b k v
  | core {b j : Nat} {rc : ReceiptDX} {k : LatticeHalfEdge} {w : Cell} {s : Side} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .foundCoreAnchor w s v →
      ProvDX c₀ rs b k v
  | anchorE {b j : Nat} {rc : ReceiptDX} {k e' : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .foundDecisionAnchor e' v →
      ProvDX c₀ rs b k v
  | axis {b j : Nat} {rc : ReceiptDX} {k e' : LatticeHalfEdge} {w : AxisEnd} :
      j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .foundAxis e' w →
      ProvDX c₀ rs b k 0
  | input {b j : Nat} {rc : ReceiptDX} {req : ParityRequest} {k : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → rc.result.input = some (req, v) → k ∈ req.path → ProvDX c₀ rs b k v
  | hit {b j : Nat} {rc : ReceiptDX} {k e' : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .cacheHit e' v →
      ProvDX c₀ rs j e' v → ProvDX c₀ rs b k v

/-- Provenance derivations without an initial root. -/
inductive ProvDXE (rs : List ReceiptDX) : Nat → LatticeHalfEdge → Parity → Prop
  | core {b j : Nat} {rc : ReceiptDX} {k : LatticeHalfEdge} {w : Cell} {s : Side} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .foundCoreAnchor w s v →
      ProvDXE rs b k v
  | anchorE {b j : Nat} {rc : ReceiptDX} {k e' : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .foundDecisionAnchor e' v →
      ProvDXE rs b k v
  | axis {b j : Nat} {rc : ReceiptDX} {k e' : LatticeHalfEdge} {w : AxisEnd} :
      j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .foundAxis e' w →
      ProvDXE rs b k 0
  | input {b j : Nat} {rc : ReceiptDX} {req : ParityRequest} {k : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → rc.result.input = some (req, v) → k ∈ req.path → ProvDXE rs b k v
  | hit {b j : Nat} {rc : ReceiptDX} {k e' : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .cacheHit e' v →
      ProvDXE rs j e' v → ProvDXE rs b k v

theorem ProvDX.mono {c₀ : CurveCache} {rs : List ReceiptDX} {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvDX c₀ rs b k v) : ∀ b', b ≤ b' → ProvDX c₀ rs b' k v := by
  induction h with
  | initial hk => intro b' _; exact ProvDX.initial hk
  | @core b j rc k w s v hj hrc hk hout => intro b' hb; exact ProvDX.core (j := j) (by omega) hrc hk hout
  | @anchorE b j rc k e' v hj hrc hk hout => intro b' hb; exact ProvDX.anchorE (j := j) (by omega) hrc hk hout
  | @axis b j rc k e' w hj hrc hk hout => intro b' hb; exact ProvDX.axis (j := j) (by omega) hrc hk hout
  | @input b j rc req k v hj hrc hin hk => intro b' hb; exact ProvDX.input (j := j) (by omega) hrc hin hk
  | @hit b j rc k e' v hj hrc hk hhit hdep _ => intro b' hb; exact ProvDX.hit (j := j) (by omega) hrc hk hhit hdep

/-- Shifting a derivation past a receipt. -/
theorem ProvDX.shift {c c' : CurveCache} {rc : ReceiptDX} {rs : List ReceiptDX}
    (hc' : ∀ p ∈ c'.entries, ProvDX c (rc :: rs) 1 p.1 p.2) {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvDX c' rs b k v) : ProvDX c (rc :: rs) (b + 1) k v := by
  induction h with
  | @initial b k v hk => exact ProvDX.mono (hc' _ hk) (b + 1) (by omega)
  | @core b j rc k w s v hj hrc hk hout =>
    exact ProvDX.core (j := j + 1) (by omega) (by rw [List.getElem?_cons_succ]; exact hrc) hk hout
  | @anchorE b j rc k e' v hj hrc hk hout =>
    exact ProvDX.anchorE (j := j + 1) (by omega) (by rw [List.getElem?_cons_succ]; exact hrc) hk hout
  | @axis b j rc k e' w hj hrc hk hout =>
    exact ProvDX.axis (j := j + 1) (by omega) (by rw [List.getElem?_cons_succ]; exact hrc) hk hout
  | @input b j rc req k v hj hrc hin hk =>
    exact ProvDX.input (j := j + 1) (by omega) (by rw [List.getElem?_cons_succ]; exact hrc) hin hk
  | @hit b j rc k e' v hj hrc hk hhit _ ih =>
    exact ProvDX.hit (j := j + 1) (by omega) (by rw [List.getElem?_cons_succ]; exact hrc) hk hhit ih

/-- From the empty cache no derivation uses an initial root. -/
theorem provDX_of_empty {rs : List ReceiptDX} {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvDX CurveCache.empty rs b k v) : ProvDXE rs b k v := by
  induction h with
  | initial hk => cases hk
  | @core b j rc k w s v hj hrc hk hout => exact ProvDXE.core (j := j) hj hrc hk hout
  | @anchorE b j rc k e' v hj hrc hk hout => exact ProvDXE.anchorE (j := j) hj hrc hk hout
  | @axis b j rc k e' w hj hrc hk hout => exact ProvDXE.axis (j := j) hj hrc hk hout
  | @input b j rc req k v hj hrc hin hk => exact ProvDXE.input (j := j) hj hrc hin hk
  | @hit b j rc k e' v hj hrc hk hhit _ ih => exact ProvDXE.hit (j := j) hj hrc hk hhit ih

section Values
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
  (c : CurveCache) (fuel : Nat)

/-- A raw value is the step's value (no input was requested). -/
theorem traceDX_value_of_raw (v : Parity) (hv : (traceD R o ov ctx c fuel).outcome.value = some v) :
    (traceDX R o ov a ctx c fuel).value = some v := by
  have hne : (traceD R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor := by
    intro h
    rw [h] at hv
    cases hv
  rw [traceDX_value_open R o ov a ctx c fuel hne]
  exact hv

/-- A recorded input is the step's value. -/
theorem traceDX_value_of_input (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    (traceDX R o ov a ctx c fuel).value = some v := by
  unfold CompletedD.value
  rw [hin]

end Values

section Fold
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)

/-- A receipt without a value leaves its cache unchanged. -/
theorem receiptDX_noValue_cache (items : List (DecisionContext × Nat)) (c : CurveCache) (rc : ReceiptDX)
    (h : rc ∈ (foldDX R o ov a items c).1) (hv : rc.result.value = none) : rc.result.cache = rc.cacheBefore := by
  have he := receiptDX_exec R o ov a items c rc h
  rw [he] at hv ⊢
  have hne : (traceD R o ov rc.ctx rc.cacheBefore rc.fuel).outcome ≠ .closedWithoutAnchor := by
    intro hcl
    rw [traceDX_value_closed R o ov a rc.ctx rc.cacheBefore rc.fuel hcl] at hv
    cases hv
  rw [traceDX_cache_open R o ov a rc.ctx rc.cacheBefore rc.fuel hne]
  rw [traceDX_value_open R o ov a rc.ctx rc.cacheBefore rc.fuel hne] at hv
  exact cache_of_noneD R o ov rc.ctx (normalise R o rc.ctx.start) rc.cacheBefore rc.fuel
    (normalise R o rc.ctx.start) 0 [] hv

/-- The entries of the cache a completed step leaves are explained by the cache it received and the step
itself, at bound 1: an initial entry, a core, E or D root, the step's recorded input, or a hit on a received
entry. -/
theorem receiptDX_explains (ctx : DecisionContext) (fuel : Nat) (c : CurveCache) (rs : List ReceiptDX) :
    ∀ p ∈ (traceDX R o ov a ctx c fuel).cache.entries,
      ProvDX c (⟨ctx, fuel, c, traceDX R o ov a ctx c fuel⟩ :: rs) 1 p.1 p.2 := by
  intro p hp
  have hidx : (⟨ctx, fuel, c, traceDX R o ov a ctx c fuel⟩ :: rs)[0]? =
      some ⟨ctx, fuel, c, traceDX R o ov a ctx c fuel⟩ := List.getElem?_cons_zero
  by_cases h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor
  · rw [traceDX_cache_closed R o ov a ctx c fuel h] at hp
    rcases (CurveCache.mem_insert_iff _ _ _ p).mp hp with ⟨hk, hv⟩ | h'
    · have hin := traceDX_input_closed R o ov a ctx c fuel h
      exact ProvDX.input (j := 0) (by omega) hidx (by show (traceDX R o ov a ctx c fuel).input = _; rw [hv]; exact hin) hk
    · exact ProvDX.initial h'
  · rw [traceDX_cache_open R o ov a ctx c fuel h] at hp
    rcases traceD_inserted_observed R o ov ctx c fuel p hp with h' | ⟨hpath, hval⟩
    · exact ProvDX.initial h'
    · have hraw : (⟨ctx, fuel, c, traceDX R o ov a ctx c fuel⟩ : ReceiptDX).result.raw = traceD R o ov ctx c fuel :=
        traceDX_raw R o ov a ctx c fuel
      cases hout : (traceD R o ov ctx c fuel).outcome with
      | cacheHit e' v' =>
        rw [hout] at hval
        cases hval
        obtain ⟨_, _, _, hl⟩ := hit_stateD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] e' p.2 hout
        refine ProvDX.hit (j := 0) (by omega) hidx (by rw [hraw]; exact hpath) (by rw [hraw]; exact hout) ?_
        exact ProvDX.initial (CurveCache.lookup_some_mem c e' p.2 hl)
      | foundCoreAnchor w s v' =>
        rw [hout] at hval
        cases hval
        exact ProvDX.core (j := 0) (by omega) hidx (by rw [hraw]; exact hpath) (by rw [hraw]; exact hout)
      | foundDecisionAnchor e' v' =>
        rw [hout] at hval
        cases hval
        exact ProvDX.anchorE (j := 0) (by omega) hidx (by rw [hraw]; exact hpath) (by rw [hraw]; exact hout)
      | foundAxis e' w =>
        rw [hout] at hval
        have hp2 : p.2 = 0 := (Option.some.inj hval).symm
        rw [hp2]
        exact ProvDX.axis (j := 0) (by omega) hidx (by rw [hraw]; exact hpath) (by rw [hraw]; exact hout)
      | closedWithoutAnchor => exact absurd hout h
      | exhausted e' s =>
        rw [hout] at hval
        cases hval

/-- **Provenance of the completed D-aware fold.** Every entry of the final cache, and every cache-hit value,
has a finite derivation from the initial cache and the receipts, cache hits depending on strictly earlier
receipts, D roots retaining their state and witness, and supplied answers appearing as explicit input roots. -/
theorem foldDX_prov : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (∀ p ∈ (foldDX R o ov a items c).2.1.entries,
      ProvDX c (foldDX R o ov a items c).1 (foldDX R o ov a items c).1.length p.1 p.2) ∧
    (∀ (j : Nat) (rc : ReceiptDX), (foldDX R o ov a items c).1[j]? = some rc →
      ∀ (e' : LatticeHalfEdge) (v : Parity), rc.result.raw.outcome = .cacheHit e' v →
        ProvDX c (foldDX R o ov a items c).1 j e' v) := by
  intro items
  induction items with
  | nil =>
    intro c
    refine ⟨fun p hp => ProvDX.initial hp, ?_⟩
    intro j rc h
    have h' : ([] : List ReceiptDX)[j]? = some rc := h
    rw [List.getElem?_nil] at h'
    cases h'
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    have hexp := receiptDX_explains R o ov a ctx fuel c (foldDX R o ov a rest (traceDX R o ov a ctx c fuel).cache).1
    obtain ⟨ih1, ih2⟩ := ih (traceDX R o ov a ctx c fuel).cache
    rw [foldDX_cons]
    constructor
    · intro p hp
      rw [List.length_cons]
      exact ProvDX.shift hexp (ih1 p hp)
    · intro j rc h e' v hhit
      cases j with
      | zero =>
        rw [List.getElem?_cons_zero] at h
        cases h
        simp only at hhit
        rw [traceDX_raw] at hhit
        obtain ⟨_, _, _, hl⟩ := hit_stateD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] e' v hhit
        exact ProvDX.initial (CurveCache.lookup_some_mem c e' v hl)
      | succ j =>
        rw [List.getElem?_cons_succ] at h
        exact ProvDX.shift hexp (ih2 j rc h e' v hhit)

/-- **Empty-cache provenance.** From the empty cache every cached label derives from a core anchor, E, D or a
recorded additional input, through strictly earlier cache dependencies: no unexplained initial root. -/
theorem foldDXFromEmpty_prov (items : List (DecisionContext × Nat)) :
    (∀ p ∈ (foldDXFromEmpty R o ov a items).2.1.entries,
      ProvDXE (foldDXFromEmpty R o ov a items).1 (foldDXFromEmpty R o ov a items).1.length p.1 p.2) ∧
    (∀ (j : Nat) (rc : ReceiptDX), (foldDXFromEmpty R o ov a items).1[j]? = some rc →
      ∀ (e' : LatticeHalfEdge) (v : Parity), rc.result.raw.outcome = .cacheHit e' v →
        ProvDXE (foldDXFromEmpty R o ov a items).1 j e' v) := by
  obtain ⟨h1, h2⟩ := foldDX_prov R o ov a items CurveCache.empty
  exact ⟨fun p hp => provDX_of_empty (h1 p hp), fun j rc h e' v hh => provDX_of_empty (h2 j rc h e' v hh)⟩

/-- **Insertions are restricted to recorded keys.** Every labelled entry added by the fold lies on a recorded
raw path of a receipt whose value — raw or supplied — is that label; inspecting a tile mate creates no key
for an unrecorded state. -/
theorem foldDX_entries_observed : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    ∀ p ∈ (foldDX R o ov a items c).2.1.entries,
      p ∈ c.entries ∨ ∃ rc ∈ (foldDX R o ov a items c).1,
        p.1 ∈ rc.result.raw.path ∧ rc.result.value = some p.2 := by
  intro items
  induction items with
  | nil => intro c p hp; exact Or.inl hp
  | cons x rest ih =>
    intro c p hp
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons] at hp ⊢
    rcases ih (traceDX R o ov a ctx c fuel).cache p hp with h | ⟨rc, hrc, hpath, hval⟩
    · rcases traceDX_inserted R o ov a ctx c fuel p h with h' | ⟨hpath, hval⟩
      · exact Or.inl h'
      · right
        refine ⟨⟨ctx, fuel, c, traceDX R o ov a ctx c fuel⟩, List.mem_cons_self .., ?_, hval⟩
        show p.1 ∈ (traceDX R o ov a ctx c fuel).raw.path
        rw [traceDX_raw]
        exact hpath
    · exact Or.inr ⟨rc, List.mem_cons_of_mem _ hrc, hpath, hval⟩

/-- A D root carries the recorded state, its endpoint witness and the label 0: the receipt's raw outcome is
the D outcome at a directed state within its budget, carrying the local witness, with value 0 and no input. -/
theorem receiptDX_axis_root (items : List (DecisionContext × Nat)) (c : CurveCache) (j : Nat) (rc : ReceiptDX)
    (hj : (foldDX R o ov a items c).1[j]? = some rc) (e' : LatticeHalfEdge) (w : AxisEnd)
    (hout : rc.result.raw.outcome = .foundAxis e' w) :
    rc.result.input = none ∧ rc.result.value = some 0 ∧
      ∃ n, n ≤ rc.fuel ∧ (lookupTiling R o).curveGraph.power n (normalise R o rc.ctx.start) = e' ∧
        AxisWitness R o e' w := by
  obtain ⟨h1, h2, _, n, hn, hpow, _, hw⟩ :=
    foldDX_axis_explicit R o ov a items c rc (mem_of_getElemOpt _ _ _ hj) e' w hout
  exact ⟨h1, h2, n, hn, hpow, hw⟩

end Fold

/-! ## Conditional actual-history correctness -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **One completed D-aware step is sound** under the actual-return premises (reflection invariance for D),
a valid context, a sound initial cache and the correctness premise for the answer it recorded (if any): the
augmented cache is sound with entry keys, and every returned label — raw or supplied — is the actual crossing
parity of the starting other arc with the correct decision bit. -/
theorem traceDX_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (c : CurveCache)
    (hc : CurveCache.Sound σ₀ hb i c) (hk : c.KeysEntry) (fuel : Nat)
    (ha : ∀ req v, (traceDX R o ov a ctx c fuel).input = some (req, v) → AnswerCorrect σ₀ hb i req v) :
    CurveCache.Sound σ₀ hb i (traceDX R o ov a ctx c fuel).cache ∧ (traceDX R o ov a ctx c fuel).cache.KeysEntry ∧
    ∀ v, (traceDX R o ov a ctx c fuel).value = some v →
      historyParity σ₀ hb i ctx.start = v ∧ decisionParity σ₀ i ctx = ctx.kind.bitOf v := by
  by_cases h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor
  · have hin := traceDX_input_closed R o ov a ctx c fuel h
    have hans : historyParity σ₀ hb i (normalise R o ctx.start) =
        a ⟨normalise R o ctx.start, (traceD R o ov ctx c fuel).path⟩ := ha _ _ hin
    have hstart : historyParity σ₀ hb i ctx.start =
        a ⟨normalise R o ctx.start, (traceD R o ov ctx c fuel).path⟩ := by
      rw [← normalise_label hR hb hi o ho ctx.start]
      exact hans
    refine ⟨?_, ?_, ?_⟩
    · rw [traceDX_cache_closed R o ov a ctx c fuel h]
      apply CurveCache.insert_sound hc
      intro k hk'
      rw [← hstart]
      exact (historyParity_connected σ₀ hb i hi (traceD_path_on_curve hR hb o ho ov ctx c fuel k hk').1).symm
    · rw [traceDX_cache_closed R o ov a ctx c fuel h]
      apply CurveCache.insert_keysEntry hk
      intro k hk'
      exact (traceD_path_on_curve hR hb o ho ov ctx c fuel k hk').2
    · intro v hval
      rw [traceDX_value_closed R o ov a ctx c fuel h] at hval
      cases hval
      refine ⟨hstart, ?_⟩
      rw [hv.decisionParity_eq hb hi, hstart]
  · obtain ⟨hc', hk'⟩ := traceD_cache_sound hR hb hi hρ o ho ov hov ctx hv c hc hk fuel
    rw [traceDX_cache_open R o ov a ctx c fuel h]
    refine ⟨hc', hk', ?_⟩
    intro v hval
    rw [traceDX_value_open R o ov a ctx c fuel h] at hval
    exact ⟨traceD_value_sound hR hb hi hρ o ho ov hov ctx hv c hc fuel v hval,
      traceD_decision hR hb hi hρ o ho ov hov ctx hv c hc fuel v hval⟩

/-- **Receipts are sound** under the correctness premise for the answers the fold actually recorded. -/
theorem receiptsDX_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) :
    ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (∀ x ∈ items, ValidContext σ₀ i x.1) →
    AnswersCorrectOn σ₀ hb i a (ReceiptDX.requests (foldDX R o ov a items c).1) →
    CurveCache.Sound σ₀ hb i c → c.KeysEntry →
    (∀ rc ∈ (foldDX R o ov a items c).1,
      CurveCache.Sound σ₀ hb i rc.cacheBefore ∧ rc.cacheBefore.KeysEntry ∧ ValidContext σ₀ i rc.ctx ∧
      CurveCache.Sound σ₀ hb i rc.result.cache ∧
      ∀ v, rc.result.value = some v →
        historyParity σ₀ hb i rc.ctx.start = v ∧ decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v) ∧
    CurveCache.Sound σ₀ hb i (foldDX R o ov a items c).2.1 ∧
    (foldDX R o ov a items c).2.1.KeysEntry := by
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
    rw [foldDX_cons] at ha
    have ha' : AnswersCorrectOn σ₀ hb i a ((traceDX R o ov a ctx c fuel).requests ++
        ReceiptDX.requests (foldDX R o ov a rest (traceDX R o ov a ctx c fuel).cache).1) := ha
    obtain ⟨ha1, ha2⟩ := answersCorrectOn_append ha'
    have hstep : ∀ req v, (traceDX R o ov a ctx c fuel).input = some (req, v) → AnswerCorrect σ₀ hb i req v := by
      intro req v hin
      have hmem : req ∈ (traceDX R o ov a ctx c fuel).requests := (CompletedD.mem_requests _ req).mpr ⟨v, hin⟩
      have hcorr := ha1 req hmem
      obtain ⟨_, _, _, hveq⟩ := traceDX_input_some R o ov a ctx c fuel req v hin
      rw [hveq]
      exact hcorr
    obtain ⟨hc', hk', hval⟩ := traceDX_sound hR hb hi hρ o ho ov hov a ctx hv c hc hk fuel hstep
    obtain ⟨ihr, ihs, ihk⟩ := ih (traceDX R o ov a ctx c fuel).cache hrest ha2 hc' hk'
    rw [foldDX_cons]
    refine ⟨?_, ihs, ihk⟩
    intro rc h
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact ⟨hc, hk, hv, hc', hval⟩
    · exact ihr rc h

/-- **D's label is the actual crossing parity 0 of the receiving context's starting other arc**, from the
proved axis theorem alone — no answer correctness, no sound initial cache, no visitedness correctness; a
valid context, the realising record at a block-aligned reflection-invariant return and a correct rotor
oracle suffice. -/
theorem foldDX_axis_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) :
    ∀ rc ∈ (foldDX R o ov a items c).1, ∀ (e' : LatticeHalfEdge) (w : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' w →
      historyParity σ₀ hb i rc.ctx.start = 0 ∧ rc.result.value = some 0 := by
  intro rc h e' w hout
  have hitem : (rc.ctx, rc.fuel) ∈ items := by
    rw [← receiptsDX_align R o ov a items c]
    exact List.mem_map.mpr ⟨rc, h, rfl⟩
  have hv : ValidContext σ₀ i rc.ctx := hvalid (rc.ctx, rc.fuel) hitem
  have hexec := receiptDX_exec R o ov a items c rc h
  rw [hexec, traceDX_raw] at hout
  refine ⟨traceD_axis_sound hR hb hρ o ho ov rc.ctx hv rc.cacheBefore rc.fuel e' w hout, ?_⟩
  rw [hexec]
  exact (traceDX_axis R o ov a rc.ctx rc.cacheBefore rc.fuel e' w hout).2.1

/-- **Every derived label is the actual crossing parity of its key**: an initial entry by the initial cache's
soundness; a core, E, D, input or hit root by the soundness of the receipt that recorded the key. -/
theorem provDX_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (ha : AnswersCorrectOn σ₀ hb i a (ReceiptDX.requests (foldDX R o ov a items c).1))
    (hc : CurveCache.Sound σ₀ hb i c) (hk : c.KeysEntry) {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvDX c (foldDX R o ov a items c).1 b k v) : historyParity σ₀ hb i k = v := by
  have hs := (receiptsDX_sound hR hb hi hρ o ho ov hov a items c hvalid ha hc hk).1
  have key : ∀ (rc : ReceiptDX), rc ∈ (foldDX R o ov a items c).1 → k ∈ rc.result.raw.path →
      rc.result.value = some v → historyParity σ₀ hb i k = v := by
    intro rc hrc hpath hval
    obtain ⟨_, _, _, _, hval'⟩ := hs rc hrc
    have hres := receiptDX_exec R o ov a items c rc hrc
    rw [hres, traceDX_raw] at hpath
    have hcurve := (traceD_path_on_curve hR hb o ho ov rc.ctx rc.cacheBefore rc.fuel k hpath).1
    rw [← (hval' v hval).1]
    exact (historyParity_connected σ₀ hb i hi hcurve).symm
  induction h with
  | initial hk' => exact hc _ hk'
  | core hj hrc hpath hout =>
    have hmem := mem_of_getElemOpt _ _ _ hrc
    have hres := receiptDX_exec R o ov a items c _ hmem
    refine key _ hmem hpath ?_
    rw [hres] at hout ⊢
    rw [traceDX_raw] at hout
    exact traceDX_value_of_raw R o ov a _ _ _ _ (by rw [hout]; rfl)
  | anchorE hj hrc hpath hout =>
    have hmem := mem_of_getElemOpt _ _ _ hrc
    have hres := receiptDX_exec R o ov a items c _ hmem
    refine key _ hmem hpath ?_
    rw [hres] at hout ⊢
    rw [traceDX_raw] at hout
    exact traceDX_value_of_raw R o ov a _ _ _ _ (by rw [hout]; rfl)
  | axis hj hrc hpath hout =>
    have hmem := mem_of_getElemOpt _ _ _ hrc
    have hres := receiptDX_exec R o ov a items c _ hmem
    refine key _ hmem hpath ?_
    rw [hres] at hout ⊢
    rw [traceDX_raw] at hout
    exact traceDX_value_of_raw R o ov a _ _ _ _ (by rw [hout]; rfl)
  | input hj hrc hin hpath =>
    have hmem := mem_of_getElemOpt _ _ _ hrc
    have hres := receiptDX_exec R o ov a items c _ hmem
    rw [hres] at hin
    obtain ⟨_, _, hp, _⟩ := traceDX_input_some R o ov a _ _ _ _ _ hin
    refine key _ hmem ?_ ?_
    · rw [hres, traceDX_raw, ← hp]
      exact hpath
    · rw [hres]
      exact traceDX_value_of_input R o ov a _ _ _ _ _ hin
  | hit hj hrc hpath hhit _ _ =>
    have hmem := mem_of_getElemOpt _ _ _ hrc
    have hres := receiptDX_exec R o ov a items c _ hmem
    refine key _ hmem hpath ?_
    rw [hres] at hhit ⊢
    rw [traceDX_raw] at hhit
    exact traceDX_value_of_raw R o ov a _ _ _ _ (by rw [hhit]; rfl)

/-- **Decision correctness of the completed D-aware fold**: every returned label — raw (D's 0 included) or
supplied — gives the receiving context's decision bit through its kind's `bitOf`, under the answer-correctness
premise; D gives bit 0 at node 7 and bit 1 at node 11. -/
theorem foldDX_decisions_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (ha : AnswersCorrectOn σ₀ hb i a (ReceiptDX.requests (foldDX R o ov a items c).1))
    (hc : CurveCache.Sound σ₀ hb i c) (hk : c.KeysEntry) :
    ∀ rc ∈ (foldDX R o ov a items c).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v := by
  intro rc h v hv
  exact (((receiptsDX_sound hR hb hi hρ o ho ov hov a items c hvalid ha hc hk).1 rc h).2.2.2.2 v hv).2

/-- The empty-start form: no soundness of an initial cache is assumed. -/
theorem foldDXFromEmpty_decisions_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (ha : AnswersCorrectOn σ₀ hb i a (ReceiptDX.requests (foldDXFromEmpty R o ov a items).1)) :
    ∀ rc ∈ (foldDXFromEmpty R o ov a items).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v :=
  foldDX_decisions_correct hR hb hi hρ o ho ov hov a items CurveCache.empty hvalid ha
    (CurveCache.empty_sound σ₀ hb i) CurveCache.empty_keysEntry

/-- The decision bit of a D-resolved context: `bitOf 0` — 0 at node 7, 1 at node 11 — from the axis theorem
alone. -/
theorem foldDX_axis_decision (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) :
    ∀ rc ∈ (foldDX R o ov a items c).1, ∀ (e' : LatticeHalfEdge) (w : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' w →
      rc.result.value = some 0 ∧ decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf 0 := by
  intro rc h e' w hout
  have hitem : (rc.ctx, rc.fuel) ∈ items := by
    rw [← receiptsDX_align R o ov a items c]
    exact List.mem_map.mpr ⟨rc, h, rfl⟩
  have hv : ValidContext σ₀ i rc.ctx := hvalid (rc.ctx, rc.fuel) hitem
  obtain ⟨hhist, hval⟩ := foldDX_axis_history hR hb hρ o ho ov a items c hvalid rc h e' w hout
  refine ⟨hval, ?_⟩
  rw [hv.decisionParity_eq hb hi, hhist]

/-- **Completion with correctness**: under adequate budgets and the answer-correctness premise, every supplied
context receives a value and that value is its correct decision bit. -/
theorem foldDX_complete_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (ha : AnswersCorrectOn σ₀ hb i a (ReceiptDX.requests (foldDX R o ov a items c).1))
    (hc : CurveCache.Sound σ₀ hb i c) (hk : c.KeysEntry)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (foldDX R o ov a items c).1, ∃ v, rc.result.value = some v ∧
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v := by
  intro rc h
  obtain ⟨v, hv⟩ := foldDX_complete hR hb o ho ov a items c hbudget rc h
  exact ⟨v, hv, foldDX_decisions_correct hR hb hi hρ o ho ov hov a items c hvalid ha hc hk rc h v hv⟩

end Actual

/-- **Determinism combined with soundness.** Two actual returns realising the same record, the same supplied
contexts valid in both, both oracle pairs correct for their own return, each answer function correct on the
requests its own execution recorded, an initial cache sound for both, and agreement of the second oracle pair
and answer function on the first execution's complete recorded footprint (parity answers included): the two
executions are identical and every resolved decision is the same correct bit in both. -/
theorem foldDX_decisions_ext {R : StoredArcState} {σ₀ σ₀' : SymbolField} {i i' : Nat}
    (hR : RealisesArcs R σ₀ i) (hR' : RealisesArcs R σ₀' i') (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (hi : i % 2 = 1) (hi' : i' % 2 = 1) (hρ : ReflInvariant σ₀) (hρ' : ReflInvariant σ₀')
    (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ho' : RotorOracleCorrect σ₀' hb' i' R o')
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (hov' : VisOracleCorrect σ₀' hb' i' R.erase ov') (a a' : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) (hvalid' : ∀ x ∈ items, ValidContext σ₀' i' x.1)
    (ha : AnswersCorrectOn σ₀ hb i a (ReceiptDX.requests (foldDX R o ov a items c).1))
    (ha' : AnswersCorrectOn σ₀' hb' i' a' (ReceiptDX.requests (foldDX R o' ov' a' items c).1))
    (hc : CurveCache.Sound σ₀ hb i c) (hc' : CurveCache.Sound σ₀' hb' i' c) (hk : c.KeysEntry)
    (hagree : ∀ ev ∈ (foldDX R o ov a items c).2.2, ev.AgreesWith R o' ov' a') :
    foldDX R o' ov' a' items c = foldDX R o ov a items c ∧
    ∀ rc ∈ (foldDX R o ov a items c).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v ∧ decisionParity σ₀' i' rc.ctx = rc.ctx.kind.bitOf v := by
  have hdet := foldDX_det R o o' ov ov' a a' items c hagree
  refine ⟨hdet, ?_⟩
  intro rc h v hv
  refine ⟨foldDX_decisions_correct hR hb hi hρ o ho ov hov a items c hvalid ha hc hk rc h v hv, ?_⟩
  have h' : rc ∈ (foldDX R o' ov' a' items c).1 := by rw [hdet]; exact h
  exact foldDX_decisions_correct hR' hb' hi' hρ' o' ho' ov' hov' a' items c hvalid' ha' hc' hk rc h' v hv

end TurmiteLean.Parity
