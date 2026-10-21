# Observable-state parity recovery and the core M7 anchors — correspondence report

Status: **COMPLETE within its bounded scope** (written 2026-10-21 13:25 BST). An observable record with no hidden input carries exactly M6's stored fields; state-only decoders recover σ_i mod 2 and σ_{i+2} mod 2 on K2 in the frozen validator's priority; the anchor values of M7 Lemma P2 (B1)–(B3) and (C) are functions of the record, the named arc and one optional local observation, proved equal to the actual crossing parity of every block-aligned return; and the node-(7′)/(11′) formulas are decided by any recognised anchor. No empirical execution occurred; the frozen validator was read, never imported or executed. Every proof is kernel-checked (verification in §8).

Branch `lean/anchor-recovery-2026-10-21` from the reviewed baseline `bdef5b8`. The instruction is recorded verbatim in [anchor_recovery_instruction_verbatim.md](anchor_recovery_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched; no earlier commit was amended; nothing was pushed.

## 1. Sources

* M6_DEPENDENCY_GRAPH.md §0: the stored fields of S_i = D₂′(i) and the domains Π_i, dom(N_i) (line 9); (K1)–(K4), in particular (K2) and the cells where σ_i mod 2 is NOT fixed (line 11); node (2) (lines 23–28: the three (K2) rules for σ_{i+2} mod 2 on cells(Γ_{i+2})); node (7) (lines 40–52: the [PAR] read at y with the certificates fossil ⇒ 1, companion ⇒ 0, unvisited ⇒ 0); node (11) (lines 62–67: the complemented read at z).
* M7_PARITY_REDUCTION.md v4 §1.2 (line 17: the flip law and the roles' parities), Lemma P0 (line 21), Lemma P1 (line 23), §1.3 with (DC) (lines 25–27), and §3 (lines 47–55: the definition of anchor cells (B1)–(B3), (C); Lemma P2 with its proofs; Theorem M7.1).
* The frozen validator `results/theory/milestone6/2026-10-19/m6_transport_validate.py`, by static inspection only: `sigma_i2_parity` (lines 189–194 — `c1` first with `[c1 = 1 ∧ y ∉ F1]`, then `c0` with `[c0 = 1 ∧ y ∉ F0]`, then the stored `pi`), the (K2) domain `k2 = cells0 ∪ cells1 ∪ pi` (line 429) and the oracle contract refusing `Q_par` inside it (line 130).
* The existing Lean reports, in particular [decision_domain_report.md](decision_domain_report.md) (the semantic projection `StoredProjection`/`storedProjection`, the domains, the history theorems this milestone builds on).

## 2. Erratum to the decision-domain report, and the corrected comment

[decision_domain_report.md](decision_domain_report.md) §2 states: "A companion may pass a site twice and two arcs of a cell may lie on one component". The first clause is wrong at an attachment site. At a singly passed attachment site x of lap j the origin curve holds one arc of x and the companion is the curve through the other arc; a curve through the site's origin-curve arc is Γ_j itself, so the companion passes its site once. What is true, and all that the definitions ever used, is that a companion may pass OTHER cells twice and may have several attachment sites. The historical report is preserved as written; the correction is recorded here. The source comment in `TurmiteLean/Parity/Companions.lean` is corrected accordingly (no definition or theorem meaning changed — `AttachedAt`, `OnCompanion` and every theorem of that module are byte-identical), and the fact is now a theorem:

```
theorem companion_site_once (σ : SymbolField) (x : Cell) (u : Side) (h : AttachedAt σ x u) (s : Side)
    (hs : OnGamma σ ⟨x, s⟩) : ¬ (tiling σ).CurveConnected ⟨x, u⟩ ⟨x, s⟩      -- Anchors.lean
```

## 3. The observable state (`TurmiteLean/Parity/Observable.lean`)

```
structure ObservableState where
  G0 : LatticeHalfEdge → Prop     c0 : Cell → Nat     F0 : Cell → Prop     att : LatticeHalfEdge → Prop
  G1 : LatticeHalfEdge → Prop     c1 : Cell → Nat     F1 : Cell → Prop     fos : LatticeHalfEdge → Prop
  N : {x : Cell // ObsN G0 G1 fos x} → Bool
  π : {x : Cell // ObsPi G0 G1 fos x} → Parity
```

The type mentions no σ₀, no return index, no walker history and no global label. The partial fields are functions on subtypes whose domains are derived from the record's own arc sets: `ArcCells A x := ∃ s, A ⟨x, s⟩`; `ObsPi G0 G1 fos x := ArcCells fos x ∧ ¬ ArcCells G0 x ∧ ¬ ArcCells G1 x` (the stored fossil-cell superset off both origin curves — not narrowed to Γ_{i+2} or U_i); `ObsK2 := ArcCells G0 ∨ ArcCells G1 ∨ ObsPi`; `ObsN x := ObsK2 x ∨ ∃ s, ObsK2 (neighbour x s)`. The abbreviations `S.Gamma0Cell`, `S.Gamma1Cell`, `S.FosCell`, `S.PiDom`, `S.K2Dom`, `S.NDom` are these domains at a record `S`. No off-domain payload exists for a decoder to read.

**Realisation** (`structure Realises (S : ObservableState) (σ₀ : SymbolField) (i : Nat) : Prop`): each of G0, c0, F0, att, G1, c1, F1, fos equals the corresponding field of the previous milestone's semantic projection `storedProjection σ₀ i` (named by `storedProjection_G0` … `storedProjection_fos`, all `rfl`), and `N`, `π` agree with the projection's on their domains — which coincide: `Realises.pi_iff : S.PiDom x ↔ PiDomain σ₀ i x`, `Realises.k2_iff : S.K2Dom x ↔ K2 σ₀ i x`, `Realises.n_iff : S.NDom x ↔ NDomain σ₀ i x`, with the pointwise forms `Realises.G0_iff`, `G1_iff`, `F0_iff`, `F1_iff`, `att_iff`, `fos_iff`, `c0_eq`, `c1_eq`, `N_eq`, `π_eq`. The relation identifies the permitted stored fields; it assumes nothing about decoders or anchors.

**Construction from the actual return**: `observe σ₀ i : ObservableState` has the projection's fields, with `N` and `π` restricted to the domains derived from those fields (`obsPi_storedProjection`, `obsN_storedProjection` are `Iff.rfl`); `observe_realises : Realises (observe σ₀ i) σ₀ i`; and `observe_actual` states, for a block-aligned start, that every field is the projection of the ACTUAL return state — G0/c0/F0/att of `(W σ₀ T_i).symbols`, G1/c1/F1/fos of `(W σ₀ T_{i+1}).symbols`, N the actual visited set `(W σ₀ T_i).visited` on dom(N), π the actual symbol parity on Π (by `W_returnTime`).

## 4. State-only parity recovery (proved)

```
noncomputable def recoverParity0 (S : ObservableState) (x : Cell) : Option Parity :=
  if S.Gamma0Cell x then some (oddMark (S.c0 x) (S.F0 x))            -- oddMark c F := if c = 1 ∧ F then 1 else 0
  else if S.Gamma1Cell x then some (oddMark (S.c1 x) (S.F1 x))
  else if h : S.PiDom x then some (S.π ⟨x, h⟩) else none
noncomputable def recoverParity2 (S : ObservableState) (x : Cell) : Option Parity :=
  if S.Gamma1Cell x then some (freshMark (S.c1 x) (S.F1 x))          -- freshMark c F := if c = 1 ∧ ¬ F then 1 else 0
  else if S.Gamma0Cell x then some (freshMark (S.c0 x) (S.F0 x))
  else if h : S.PiDom x then some (S.π ⟨x, h⟩) else none
```

Information dependencies: the branch selection reads the arc sets G0, G1, fos at x (through the derived domains) and nothing else; the values read c0, F0 on cells(Γ_i), c1, F1 on cells(Γ_{i+1}), π on Π. Neither decoder mentions σ₀, `GammaCells`, `PiDomain`, a symbol or a certificate.

* `recoverParity0_correct (σ₀) (hb : BlockAligned σ₀) (i) (S) (hS : Realises S σ₀ i) (x) (hx : S.K2Dom x) : recoverParity0 S x = some (parity (lapIter i σ₀ x))` — σ_i mod 2 on K2, from `parity_eq_oddMark` (the odd mark on an origin-curve cell, H1 for the doubly passed case) and the untouched lap i for the Γ_{i+1}-only cells.
* `recoverParity2_correct … : recoverParity2 S x = some (parity (lapIter (i + 2) σ₀ x))` — σ_{i+2} mod 2 on K2 in the validator's priority, completing the form the previous milestone left open: on Γ_{i+1} from (T2) at lap i+1 with H1 there (`parity_lap_eq_freshMark`: parity(σ + increment c) = [c = 1 ∧ not exchanged]); on Γ_i off Γ_{i+1} from (T2) at lap i with H1 there and the untouched lap i+1; on Π from the two untouched laps.
* `overlap_reconciled (…) (h0 : GammaCells σ₀ i x) (h1 : GammaCells σ₀ (i + 1) x) : freshMark c_{i+1} F_{i+1} = freshMark c_i F_i + parity (increment c_{i+1})` — on a cell of both origin curves the Γ_{i+1} description of σ_{i+2} mod 2 is the Γ_i description of σ_{i+1} mod 2 plus the lap-(i+1) count: the two stored descriptions are one quantity through (T2), which is why the Γ_i formula applies only off Γ_{i+1} and the validator's priority is the consistent one.
* `recoverParity0_none`, `recoverParity2_none : ¬ S.K2Dom x → … = none` — the explicit unavailable result.
* `parity_ext` — extensionality: two actual block-aligned returns (σ₀, i), (σ₀′, i′) realising the same record have the same σ_i mod 2 and σ_{i+2} mod 2 on its K2 domain.

## 5. The anchor rules on actual history (`TurmiteLean/Parity/Anchors.lean`)

**Certificate level** (any certificate `C : Certificate σ V 1`; K is given by a half-edge `q`, "K contains w through the named arc k" is `(tiling σ).CurveConnected q ⟨w, k⟩`, "K ≠ Γ" is `¬ OnGamma σ q`):

* `Certificate.anchor_gamma : GammaCell σ w → ¬ OnGamma σ q → CurveConnected q ⟨w,k⟩ → C.τ q = if Exchanged σ w then 0 else 1` (B1). K's arc at w is off Γ because K ≠ Γ (`not_onGamma_of_connected`), so w is passed once (the doubly passed case would put every side on Γ); the two arcs of w are the Γ arc, label 1, and K's arc; (PI) `cell_equation_arcs` and the exchange rule `exchanged_single_iff`.
* `Certificate.anchor_next_gamma_arc : ¬ GammaCell σ w → CurveConnected q ⟨w,k⟩ → OnGamma (lapSymbols σ) ⟨w,k⟩ → C.τ q = 0` (B2, named arc on Γ_{i+1}). w is untouched by the lap, so the label of ⟨w,k⟩ at σ equals its propagated label (`untouched_labels`, P1), which is the next origin label 1 + 1 = 0 (`next_gamma_label`).
* `Certificate.anchor_next_gamma_other : ¬ GammaCell σ w → GammaCell (lapSymbols σ) w → … → ¬ OnGamma (lapSymbols σ) ⟨w,k⟩ → C.τ q = if Exchanged (lapSymbols σ) w then 1 else 0` (B2, other arc). w is passed once by Γ_{i+1}; the tile of w is the same at both times (`untouched_tile`), so the Γ_{i+1} arc and the named arc are different arcs at σ; the Γ_{i+1} arc carries 0 at σ by P1; (PI) at σ with σ w = (lapSymbols σ) w (`untouched_symbol`) and the exchange rule at the next lap.
* `Certificate.anchor_fossil_arc : ¬ GammaCell σ w → CurveConnected q ⟨w,k⟩ → OnCompanion (lapSymbols σ) ⟨w,k⟩ → C.τ q = 1` (B3, fossil arc). The propagated certificate with origin label 0 gives the site's other arc the label 1 (`fossil_label`), constant along the fossil, transported to σ through the untouched cell (P1).
* `Certificate.anchor_fossil_other : ¬ GammaCell σ w → CompanionCell (lapSymbols σ) w → … → ¬ OnCompanion (lapSymbols σ) ⟨w,k⟩ → C.τ q = parity (σ w) + 1` (B3, other arc). The fossil arc f and the named arc are different arcs (derived from the named arc's non-membership and the mate closure `onCompanion_mate`); (PI) with the fossil arc's label 1. The named arc may lie on the same curve as the fossil arc; nothing about that is assumed.
* `Certificate.anchor_unvisited : V w = false → CurveConnected q ⟨w,k⟩ → C.τ q = 0` (C), for any origin label.

**Values from the stored fields only** (the information-dependency account): `b1Value F0 w := if F0 w then 0 else 1` reads F0(w); `b2Value G1 F1 w k := if G1 ⟨w,k⟩ then 0 else if F1 w then 1 else 0` reads G1 at the named arc and F1(w); `b3Value fos πw w k := if fos ⟨w,k⟩ then 1 else πw + 1` reads fos at the named arc and the stored π(w); `cValue := 0`; `cStored : Bool → Option Parity` reads the stored N(w); `cObserved : Option Bool → Option Parity` reads the one local observation. The dispatcher

```
noncomputable def anchorValue (S : ObservableState) (w : Cell) (k : Side) (obs : Option Bool) : Option Parity :=
  if S.Gamma0Cell w then some (b1Value S.F0 w)
  else if S.Gamma1Cell w then some (b2Value S.G1 S.F1 w k)
  else if h : S.PiDom w then some (b3Value S.fos (S.π ⟨w, h⟩) w k)
  else if h : S.NDom w then cStored (S.N ⟨w, h⟩)
  else cObserved obs
```

selects by the record's own domain tests at w. The (C) source is distinguished: on dom(N) the stored bit is used and the observation is ignored; outside dom(N) only the observation at w is consulted. The decoder never receives the visited set. The observation's correctness premise is `ObservationCorrect σ₀ hb i w obs := ∀ b, obs = some b → (W σ₀ T_i).visited w = b` (an observation, if made, reports the actual walker's visited flag at T_i). `anchorValue_mate` shows the named arc is well defined: naming it by the T_i mate of k at w gives the same value for a realising record.

**Soundness on actual history** (`historyParity σ₀ hb i q` is the actual crossing count of q's edge at T_i modulo 2; every proof goes through `oddCertificate_τ`, i.e. `stageCertificate_eq_history`):

```
theorem anchorValue_sound (σ₀) (hb : BlockAligned σ₀) (i) (hi : i % 2 = 1) (S) (hS : Realises S σ₀ i)
    (q) (hq : ¬ OnGamma (lapIter i σ₀) q) (w) (k) (hk : (tiling (lapIter i σ₀)).CurveConnected q ⟨w, k⟩)
    (obs) (hobs : ObservationCorrect σ₀ hb i w obs) (v) (hv : anchorValue S w k obs = some v) :
    historyParity σ₀ hb i q = v
```

with the rule-wise forms `b1_sound` (w ∈ stored cells(Γ_i): τ_i(K) = b1Value S.F0 w = [w ∉ F_i]), `b2_sound` (w ∈ stored cells(Γ_{i+1}) off Γ_i: b2Value), `b3_sound` (w ∈ stored Π: b3Value with the stored π(w)), `c_stored_sound` (N(w) = false), `c_observed_sound` (obs = some false, correct), and the raw-counter form `anchorValue_sound_counters : (W σ₀ T_i).counters q % 2 = v.val`. Each change of tiling or time is a named step: the untouched cell (lap i does not touch a cell off Γ_i: `not_gammaCell_iff`), its tile (`untouched_tile`), its labels (`untouched_labels`, P1) and its symbol (`untouched_symbol`), and `lapIter_succ'` between the stage fields T_i and T_{i+1}.

`anchors_consistent`: two recognised anchors ⟨w,k⟩, ⟨w′,k′⟩ of one curve give the same value (both equal the actual parity). `anchor_ext`: two actual returns realising one record, each with a curve off its origin curve through the same named arc, and one observation correct for both, have curves of equal actual parity whenever the value is available.

## 6. The anchors decide the formulas (proved)

```
theorem node7_anchor (… y) (h : Node7Domain σ₀ i y) (a) (ha : OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩) (b) (hb1 : b ≠ a)
    (hb2 : b ≠ (tiling (lapIter (i + 3) σ₀) y).mate a) (S) (hS : Realises S σ₀ i) (w k)
    (hk : (tiling (lapIter i σ₀)).CurveConnected ⟨y, b⟩ ⟨w, k⟩) (obs) (hobs) (v) (hv : anchorValue S w k obs = some v) :
    parity (lapIter (i + 3) σ₀ y) = v ∧ (ExchangeSet σ₀ (i + 3) y ↔ v = 1)
theorem node11_anchor (… z) (h : Node11Domain σ₀ i z) (f) (hf : AttachedArcs σ₀ (i + 3) ⟨z, f⟩) (b) … :
    parity (lapIter (i + 2) σ₀ z) = 1 + v
```

— node (7′): p′ = the anchor value; node (11′): π′ = 1 + the anchor value. K ≠ Γ_i is derived from the decision cell being off K2 (its other arc is off Γ_i), not assumed. What determines each answer: the record's fields at the anchor cell w (F0 for B1; G1 at the named arc and F1 for B2; fos at the named arc and π(w) for B3; N(w) for C on dom(N)), the named arc ⟨w, k⟩ of K at w, and the single local observation at w when w is outside dom(N) — together with the decision cell's own geometry (a, b, the role-arc membership) as in `node7_history`/`node11_history`. These are sufficiency results: a curve on which no anchor is recognised is not decided here, and nothing about necessity, irreducibility or the residual on R is claimed. `anchorValue_sound_blank` instantiates σ₀ = 0.

## 7. What is deferred

Reflection/axis anchors (D), the decision-cell anchor (E), tracing/search, caches, oracle scheduling, the twin theorem (M7.2) and residual elimination are not begun; the full M6/M7 transducer is not formalised.

## 8. Verification evidence (`docs/anchor_recovery_evidence/`)

`EVIDENCE=docs/anchor_recovery_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](anchor_recovery_evidence/verify_parity_output.txt)): PASS — the root build, the Parity root (eighteen modules, including the two new ones), each module compiled with `lake env lean`, the statement probe ([theorem_statements.txt](anchor_recovery_evidence/theorem_statements.txt), 423 named declarations), the kernel dependency audit over 706 constants with dependencies only within {propext, Classical.choice, Quot.sound} ([kernel_axiom_audit.txt](anchor_recovery_evidence/kernel_axiom_audit.txt)), no placeholder token in the 20 Lean sources, and the existing `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `sh scripts/verify.sh` also passes ([existing_verify_sh_output.txt](anchor_recovery_evidence/existing_verify_sh_output.txt)) with no tracked file changed. No existing definition or theorem was edited (Companions.lean: comment only; All.lean and the verifier: additions). The six earlier evidence archives are byte-identical to the baseline (`git diff --stat HEAD` over them is empty).

The verifier now also protects `docs/decision_domain_evidence`; the refusals were retested on a scratch replica with a build shim ([refusal_rehearsal_log.txt](anchor_recovery_evidence/refusal_rehearsal_log.txt)): the new archive plain, with a trailing slash, as a dot path, as an absolute path, through a symlink alias, a descendant through the symlink, an archive descendant, two earlier archives, an existing non-archive directory, an existing file, a path outside docs/ and docs/ itself — fourteen refusals with status 2, no build invoked, the replica unchanged.

## 9. Remaining gaps

* The decoders are proved on actual block-aligned returns (the principal class claim); the certificate-level anchor lemmas hold for any certificate with origin label 1 and are the only broader result.
* The residual input B stands: a curve with no recognised anchor of types (B1)–(B3), (C) receives no value here; this milestone does not remove B, establish closure or necessity on R, or treat the twin theorem, anchor search, trajectory dilation or Addendum 4.
* The anchors are recognised at a NAMED cell and arc; finding an anchor on a curve (the trace of §4 of M7) is not formalised, nor is the (D)/(E) anchor, the cache or the oracle schedule.
* The full M6 transducer — nodes as computations, the query policy, the oracles — is not formalised; the record and its decoders cover the parity-recovery and anchor layers only.
