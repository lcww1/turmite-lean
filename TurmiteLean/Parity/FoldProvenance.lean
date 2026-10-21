import TurmiteLean.Parity.FoldQueries

/-!
# Provenance of every cache label, and empty-cache provenance of the finite fold

`Prov c₀ rs b k v` is a finite derivation that the label `v` for the key `k` is justified by the initial
cache `c₀` and the receipts of `rs` with index below `b`: an `initial` entry of `c₀`; a `root` — a receipt
whose trace returned `v` through a core anchor or E, with `k` on its recorded path; or a `hit` — a receipt
whose trace returned `v` through a cache hit at `e'`, with `k` on its recorded path and the hit's own label
derived from the STRICTLY EARLIER receipts (`Prov c₀ rs j e' v` with `j` the receipt's index). `fold_prov`
proves such a derivation for every entry of the final cache and for every cache-hit value of the fold,
with `Prov.shift` deriving the explanation of the cache passed to each next context from the preceding
receipt — nothing is assumed about the receipts beyond the execution that produced them. `ProvE` is the
same derivation without an initial root; `prov_of_empty` and `foldFromEmpty_prov` show that from the empty
cache every label is derived from recorded core-anchor or E results through strictly earlier cache hits —
no unexplained initial root remains. The general nonempty case terminates at an explicitly identified
initial entry, justified only under the initial cache's soundness (`prov_history`).

Actual-history correctness is derived from these operational results and the completed soundness proofs
(`receipts_sound`: every receipt's trace is sound; `prov_history`: every derived label is the actual crossing
parity of its key; `fold_decisions_correct`: every returned label gives the receiving context's decision bit
through its kind's `bitOf`), and `fold_decisions_ext` combines whole-fold determinism with soundness: two
actual returns realising the same record, with the same supplied contexts valid in both and agreement on the
first execution's combined footprint, resolve every decision identically. The stored fields read by the core
anchors (including π) remain permitted inputs; nothing claims they are eliminated. Unresolved (closed) and
exhausted outcomes stay explicit and carry no label.
-/

namespace TurmiteLean.Parity
open Classical

/-- A receipt returned a value through a core anchor or E. -/
def Receipt.rootValue (rc : Receipt) (v : Parity) : Prop :=
  (∃ w k', rc.result.outcome = .foundCoreAnchor w k' v) ∨ (∃ e, rc.result.outcome = .foundDecisionAnchor e v)

/-- Provenance derivations relative to an initial cache and a receipt list, using receipts below a bound. -/
inductive Prov (c₀ : CurveCache) (rs : List Receipt) : Nat → LatticeHalfEdge → Parity → Prop
  | initial {b : Nat} {k : LatticeHalfEdge} {v : Parity} : (k, v) ∈ c₀.entries → Prov c₀ rs b k v
  | root {b j : Nat} {rc : Receipt} {k : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.path → rc.rootValue v → Prov c₀ rs b k v
  | hit {b j : Nat} {rc : Receipt} {k e' : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.path → rc.result.outcome = .cacheHit e' v →
      Prov c₀ rs j e' v → Prov c₀ rs b k v

/-- Provenance derivations without an initial root. -/
inductive ProvE (rs : List Receipt) : Nat → LatticeHalfEdge → Parity → Prop
  | root {b j : Nat} {rc : Receipt} {k : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.path → rc.rootValue v → ProvE rs b k v
  | hit {b j : Nat} {rc : Receipt} {k e' : LatticeHalfEdge} {v : Parity} :
      j < b → rs[j]? = some rc → k ∈ rc.result.path → rc.result.outcome = .cacheHit e' v →
      ProvE rs j e' v → ProvE rs b k v

theorem Prov.mono {c₀ : CurveCache} {rs : List Receipt} {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : Prov c₀ rs b k v) : ∀ b', b ≤ b' → Prov c₀ rs b' k v := by
  induction h with
  | initial hk => intro b' _; exact Prov.initial hk
  | @root b j rc k v hj hrc hk hroot => intro b' hb; exact Prov.root (j := j) (by omega) hrc hk hroot
  | @hit b j rc k e' v hj hrc hk hhit hdep _ => intro b' hb; exact Prov.hit (j := j) (by omega) hrc hk hhit hdep

/-- **Shifting a derivation past a receipt.** A derivation from the cache a receipt left, over the later
receipts, becomes a derivation from the earlier cache over the receipt and the later ones, provided the
entries of the intermediate cache are explained by the earlier cache and that receipt. -/
theorem Prov.shift {c c' : CurveCache} {rc : Receipt} {rs : List Receipt}
    (hc' : ∀ p ∈ c'.entries, Prov c (rc :: rs) 1 p.1 p.2) {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : Prov c' rs b k v) : Prov c (rc :: rs) (b + 1) k v := by
  induction h with
  | @initial b k v hk => exact Prov.mono (hc' _ hk) (b + 1) (by omega)
  | @root b j rc k v hj hrc hk hroot =>
    exact Prov.root (j := j + 1) (by omega) (by rw [List.getElem?_cons_succ]; exact hrc) hk hroot
  | @hit b j rc k e' v hj hrc hk hhit _ ih =>
    exact Prov.hit (j := j + 1) (by omega) (by rw [List.getElem?_cons_succ]; exact hrc) hk hhit ih

/-- From the empty cache no derivation uses an initial root. -/
theorem prov_of_empty {rs : List Receipt} {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : Prov CurveCache.empty rs b k v) : ProvE rs b k v := by
  induction h with
  | initial hk => cases hk
  | @root b j rc k v hj hrc hk hroot => exact ProvE.root (j := j) hj hrc hk hroot
  | @hit b j rc k e' v hj hrc hk hhit _ ih => exact ProvE.hit (j := j) hj hrc hk hhit ih

theorem mem_of_getElemOpt {α : Type} : ∀ (l : List α) (j : Nat) (a : α), l[j]? = some a → a ∈ l
  | [], _, _, h => by cases h
  | x :: l, 0, a, h => by
    rw [List.getElem?_cons_zero] at h
    cases h
    exact List.mem_cons_self ..
  | _ :: l, j + 1, a, h => by
    rw [List.getElem?_cons_succ] at h
    exact List.mem_cons_of_mem _ (mem_of_getElemOpt l j a h)

section Fold
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- A receipt without a value leaves its cache unchanged: closure and exhaustion add no labelled entry. -/
theorem receipt_noValue_cache (items : List (DecisionContext × Nat)) (c : CurveCache) (rc : Receipt)
    (h : rc ∈ (processContextsQ R o ov items c).1) (hv : rc.result.outcome.value = none) :
    rc.result.cache = rc.cacheBefore := by
  have he := (receipt_exec R o ov items c rc h).1
  rw [he] at hv ⊢
  exact cache_of_none R o ov rc.ctx (normalise R o rc.ctx.start) rc.cacheBefore rc.fuel
    (normalise R o rc.ctx.start) 0 [] hv

/-- The entries of the cache a receipt leaves are explained by the cache it received and the receipt itself,
at bound 1 (a root, or a hit on an entry of the received cache). -/
theorem receipt_explains (ctx : DecisionContext) (fuel : Nat) (c : CurveCache) (rs : List Receipt) :
    ∀ p ∈ (traceC R o ov ctx c fuel).cache.entries,
      Prov c (⟨ctx, fuel, c, (traceCQ R o ov ctx c fuel).1, (traceCQ R o ov ctx c fuel).2⟩ :: rs) 1 p.1 p.2 := by
  intro p hp
  rcases traceC_inserted_observed o ov ctx c fuel p hp with h | ⟨hpath, hval⟩
  · exact Prov.initial h
  · have hres : (⟨ctx, fuel, c, (traceCQ R o ov ctx c fuel).1, (traceCQ R o ov ctx c fuel).2⟩ : Receipt).result =
        traceC R o ov ctx c fuel := traceCQ_fst R o ov ctx c fuel
    have hidx : (⟨ctx, fuel, c, (traceCQ R o ov ctx c fuel).1, (traceCQ R o ov ctx c fuel).2⟩ :: rs)[0]? =
        some ⟨ctx, fuel, c, (traceCQ R o ov ctx c fuel).1, (traceCQ R o ov ctx c fuel).2⟩ :=
      List.getElem?_cons_zero
    cases hout : (traceC R o ov ctx c fuel).outcome with
    | cacheHit e' v' =>
      rw [hout] at hval
      cases hval
      obtain ⟨_, _, _, hl⟩ := hit_state R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] e' p.2 hout
      refine Prov.hit (j := 0) (by omega) hidx (by rw [hres]; exact hpath) (by rw [hres]; exact hout) ?_
      exact Prov.initial (CurveCache.lookup_some_mem c e' p.2 hl)
    | foundCoreAnchor w k' v' =>
      rw [hout] at hval
      cases hval
      refine Prov.root (j := 0) (by omega) hidx (by rw [hres]; exact hpath) ?_
      exact Or.inl ⟨w, k', by rw [hres]; exact hout⟩
    | foundDecisionAnchor e' v' =>
      rw [hout] at hval
      cases hval
      refine Prov.root (j := 0) (by omega) hidx (by rw [hres]; exact hpath) ?_
      exact Or.inr ⟨e', by rw [hres]; exact hout⟩
    | closedWithoutAnchor =>
      rw [hout] at hval
      cases hval
    | exhausted e' s =>
      rw [hout] at hval
      cases hval

/-- **Provenance of the fold.** Every entry of the final cache, and every cache-hit value, has a finite
derivation from the initial cache and the receipts, cache hits depending on strictly earlier receipts. -/
theorem fold_prov : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (∀ p ∈ (processContextsQ R o ov items c).2.1.entries,
      Prov c (processContextsQ R o ov items c).1 (processContextsQ R o ov items c).1.length p.1 p.2) ∧
    (∀ (j : Nat) (rc : Receipt), (processContextsQ R o ov items c).1[j]? = some rc →
      ∀ (e' : LatticeHalfEdge) (v : Parity), rc.result.outcome = .cacheHit e' v →
        Prov c (processContextsQ R o ov items c).1 j e' v) := by
  intro items
  induction items with
  | nil =>
    intro c
    refine ⟨fun p hp => Prov.initial hp, ?_⟩
    intro j rc h
    have h' : ([] : List Receipt)[j]? = some rc := h
    rw [List.getElem?_nil] at h'
    cases h'
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    have hf := traceCQ_fst R o ov ctx c fuel
    have hexp := receipt_explains R o ov ctx fuel c
      (processContextsQ R o ov rest (traceCQ R o ov ctx c fuel).1.cache).1
    obtain ⟨ih1, ih2⟩ := ih (traceCQ R o ov ctx c fuel).1.cache
    rw [processContextsQ_cons]
    rw [hf] at hexp ih1 ih2 ⊢
    constructor
    · intro p hp
      rw [List.length_cons]
      exact Prov.shift hexp (ih1 p hp)
    · intro j rc h e' v hhit
      cases j with
      | zero =>
        rw [List.getElem?_cons_zero] at h
        cases h
        simp only at hhit
        obtain ⟨_, _, _, hl⟩ := hit_state R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] e' v hhit
        exact Prov.initial (CurveCache.lookup_some_mem c e' v hl)
      | succ j =>
        rw [List.getElem?_cons_succ] at h
        exact Prov.shift hexp (ih2 j rc h e' v hhit)

/-- **Empty-cache provenance.** From the empty cache every final entry and every cache-hit value is derived
from recorded core-anchor or E results through strictly earlier cache hits: no initial root. -/
theorem foldFromEmpty_prov (items : List (DecisionContext × Nat)) :
    (∀ p ∈ (foldFromEmpty R o ov items).2.1.entries,
      ProvE (foldFromEmpty R o ov items).1 (foldFromEmpty R o ov items).1.length p.1 p.2) ∧
    (∀ (j : Nat) (rc : Receipt), (foldFromEmpty R o ov items).1[j]? = some rc →
      ∀ (e' : LatticeHalfEdge) (v : Parity), rc.result.outcome = .cacheHit e' v →
        ProvE (foldFromEmpty R o ov items).1 j e' v) := by
  obtain ⟨h1, h2⟩ := fold_prov R o ov items CurveCache.empty
  exact ⟨fun p hp => prov_of_empty (h1 p hp), fun j rc h e' v hh => prov_of_empty (h2 j rc h e' v hh)⟩

/-- Every labelled entry added by the fold belongs to a recorded observed path carrying a returned value. -/
theorem fold_entries_observed : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    ∀ p ∈ (processContextsQ R o ov items c).2.1.entries,
      p ∈ c.entries ∨ ∃ rc ∈ (processContextsQ R o ov items c).1,
        p.1 ∈ rc.result.path ∧ rc.result.outcome.value = some p.2 := by
  intro items
  induction items with
  | nil => intro c p hp; exact Or.inl hp
  | cons x rest ih =>
    intro c p hp
    obtain ⟨ctx, fuel⟩ := x
    rw [processContextsQ_cons] at hp ⊢
    rcases ih (traceCQ R o ov ctx c fuel).1.cache p hp with h | ⟨rc, hrc, hpath, hval⟩
    · rw [traceCQ_fst] at h
      rcases traceC_inserted_observed o ov ctx c fuel p h with h' | ⟨hpath, hval⟩
      · exact Or.inl h'
      · right
        refine ⟨⟨ctx, fuel, c, (traceCQ R o ov ctx c fuel).1, (traceCQ R o ov ctx c fuel).2⟩,
          List.mem_cons_self .., ?_, ?_⟩
        · show p.1 ∈ (traceCQ R o ov ctx c fuel).1.path
          rw [traceCQ_fst]
          exact hpath
        · show (traceCQ R o ov ctx c fuel).1.outcome.value = some p.2
          rw [traceCQ_fst]
          exact hval
    · exact Or.inr ⟨rc, List.mem_cons_of_mem _ hrc, hpath, hval⟩

end Fold

/-! ## Actual-history correctness from the operational results -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Receipts are sound.** Every receipt was traced with a sound cache, under a valid context, and every
value it returned is the actual crossing parity of its start with the correct decision bit; the final
cache is sound. -/
theorem receipts_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) :
    ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (∀ x ∈ items, ValidContext σ₀ i x.1) → CurveCache.Sound σ₀ hb i c → c.KeysEntry →
    (∀ rc ∈ (processContextsQ R o ov items c).1,
      CurveCache.Sound σ₀ hb i rc.cacheBefore ∧ rc.cacheBefore.KeysEntry ∧ ValidContext σ₀ i rc.ctx ∧
      CurveCache.Sound σ₀ hb i rc.result.cache ∧
      ∀ v, rc.result.outcome.value = some v →
        historyParity σ₀ hb i rc.ctx.start = v ∧ decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v) ∧
    CurveCache.Sound σ₀ hb i (processContextsQ R o ov items c).2.1 ∧
    (processContextsQ R o ov items c).2.1.KeysEntry := by
  intro items
  induction items with
  | nil =>
    intro c _ hc hk
    exact ⟨fun rc h => (by cases h), hc, hk⟩
  | cons x rest ih =>
    intro c hvalid hc hk
    obtain ⟨ctx, fuel⟩ := x
    have hv : ValidContext σ₀ i ctx := hvalid (ctx, fuel) (List.mem_cons_self ..)
    have hrest : ∀ y ∈ rest, ValidContext σ₀ i y.1 := fun y hy => hvalid y (List.mem_cons_of_mem _ hy)
    obtain ⟨hc', hk'⟩ := traceC_cache_sound hR hb hi o ho ov hov ctx hv c hc hk fuel
    have hf := traceCQ_fst R o ov ctx c fuel
    obtain ⟨ihr, ihs, ihk⟩ := ih (traceCQ R o ov ctx c fuel).1.cache hrest (by rw [hf]; exact hc') (by rw [hf]; exact hk')
    rw [processContextsQ_cons]
    refine ⟨?_, ihs, ihk⟩
    intro rc h
    rcases List.mem_cons.mp h with h | h
    · subst h
      refine ⟨hc, hk, hv, by show CurveCache.Sound σ₀ hb i (traceCQ R o ov ctx c fuel).1.cache; rw [hf]; exact hc', ?_⟩
      intro v hval
      show _ ∧ _
      have hval' : (traceC R o ov ctx c fuel).outcome.value = some v := by rw [← hf]; exact hval
      exact ⟨traceC_value_sound hR hb hi o ho ov hov ctx hv c hc fuel v hval',
        traceC_decision hR hb hi o ho ov hov ctx hv c hc fuel v hval'⟩
    · exact ihr rc h

/-- **Every derived label is the actual crossing parity of its key**: an initial entry by the initial cache's
soundness, a root or a hit by the soundness of the receipt that recorded the key on its path. -/
theorem prov_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (hc : CurveCache.Sound σ₀ hb i c) (hk : c.KeysEntry) {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : Prov c (processContextsQ R o ov items c).1 b k v) : historyParity σ₀ hb i k = v := by
  have hs := (receipts_sound hR hb hi o ho ov hov items c hvalid hc hk).1
  have key : ∀ (rc : Receipt), rc ∈ (processContextsQ R o ov items c).1 → k ∈ rc.result.path →
      rc.result.outcome.value = some v → historyParity σ₀ hb i k = v := by
    intro rc hrc hpath hval
    obtain ⟨_, _, _, _, hval'⟩ := hs rc hrc
    have hres := (receipt_exec R o ov items c rc hrc).1
    rw [hres] at hpath
    have hcurve := (traceC_path_on_curve hR hb o ho ov rc.ctx rc.cacheBefore rc.fuel k hpath).1
    rw [← (hval' v hval).1]
    exact (historyParity_connected σ₀ hb i hi hcurve).symm
  induction h with
  | initial hk' => exact hc _ hk'
  | root hj hrc hpath hroot =>
    rcases hroot with ⟨w, k', hout⟩ | ⟨e', hout⟩
    · exact key _ (mem_of_getElemOpt _ _ _ hrc) hpath (by rw [hout]; rfl)
    · exact key _ (mem_of_getElemOpt _ _ _ hrc) hpath (by rw [hout]; rfl)
  | hit hj hrc hpath hhit _ _ =>
    exact key _ (mem_of_getElemOpt _ _ _ hrc) hpath (by rw [hhit]; rfl)

/-- **Decision correctness of the fold**: every returned label gives the receiving context's decision bit. -/
theorem fold_decisions_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (hc : CurveCache.Sound σ₀ hb i c) (hk : c.KeysEntry) :
    ∀ rc ∈ (processContextsQ R o ov items c).1, ∀ v, rc.result.outcome.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v := by
  intro rc h v hv
  exact ((receipts_sound hR hb hi o ho ov hov items c hvalid hc hk).1 rc h).2.2.2.2 v hv |>.2

/-- The empty-start form: no soundness of an initial cache is assumed. -/
theorem foldFromEmpty_decisions_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) :
    ∀ rc ∈ (foldFromEmpty R o ov items).1, ∀ v, rc.result.outcome.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v :=
  fold_decisions_correct hR hb hi o ho ov hov items CurveCache.empty hvalid (CurveCache.empty_sound σ₀ hb i)
    CurveCache.empty_keysEntry

end Actual

/-- **Determinism combined with soundness.** Two actual returns realising the same record, the same supplied
contexts valid in both, both oracle pairs correct for their own return, an initial cache sound for both, and
agreement of the second pair on the first execution's combined footprint: the two executions are identical
and every resolved decision is the same correct bit in both. -/
theorem fold_decisions_ext {R : StoredArcState} {σ₀ σ₀' : SymbolField} {i i' : Nat}
    (hR : RealisesArcs R σ₀ i) (hR' : RealisesArcs R σ₀' i') (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (hi : i % 2 = 1) (hi' : i' % 2 = 1) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ho' : RotorOracleCorrect σ₀' hb' i' R o')
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (hov' : VisOracleCorrect σ₀' hb' i' R.erase ov') (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) (hvalid' : ∀ x ∈ items, ValidContext σ₀' i' x.1)
    (hc : CurveCache.Sound σ₀ hb i c) (hc' : CurveCache.Sound σ₀' hb' i' c) (hk : c.KeysEntry)
    (hagree : ∀ q ∈ (processContextsQ R o ov items c).2.2, q.AgreesWith R o' ov') :
    processContextsQ R o' ov' items c = processContextsQ R o ov items c ∧
    ∀ rc ∈ (processContextsQ R o ov items c).1, ∀ v, rc.result.outcome.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v ∧ decisionParity σ₀' i' rc.ctx = rc.ctx.kind.bitOf v := by
  have hdet := processContextsQ_det R o o' ov ov' items c hagree
  refine ⟨hdet, ?_⟩
  intro rc h v hv
  refine ⟨fold_decisions_correct hR hb hi o ho ov hov items c hvalid hc hk rc h v hv, ?_⟩
  have h' : rc ∈ (processContextsQ R o' ov' items c).1 := by rw [hdet]; exact h
  exact fold_decisions_correct hR' hb' hi' o' ho' ov' hov' items c hvalid' hc' hk rc h' v hv

end TurmiteLean.Parity
