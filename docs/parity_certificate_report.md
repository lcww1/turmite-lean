# Parity-certificate milestone — correspondence report

Status: **COMPLETE within its bounded scope.** The certificate propagation lemma P0′, the edge-parity transport P1 (one lap and its finite iteration, labels and abstract counters) and the two affine decision formulas of M7_PARITY_REDUCTION.md (DC) are kernel-checked on a faithful certificate model built on the existing Truchet geometry. No subsequent milestone (the twin theorem, Lemma P3, the anchor algorithm, walker reachability, residual elimination on R) is begun. Nothing empirical was run; Lean compilation and proof checking only.

Branch `lean/parity-certificate-2026-10-20` from the reviewed baseline `e744c53` (`maintenance/adjacent-box`; no intervening commits). The author's instruction is recorded verbatim in [parity_certificate_instruction_verbatim.md](parity_certificate_instruction_verbatim.md) (received 2026-10-20, 22:42 BST). Pre-existing untracked material (`backups/`, the `docs/postrelease_*` evidence) is untouched and remains untracked. `vant-hunts` and `Turmites` were read only.

## 0. Inputs checked

The authoritative M7 inputs were verified by hash against the named vant-hunts commit `81857bb` (git objects, read-only) and against the working-tree files: `M7_PARITY_REDUCTION.md` = `fee7c3b1f3622ce265acd2be35fe5b4c6244def88ee88617e534325ad8d2a118`, `M7_DEPENDENCY_AUDIT.md` = `6fd49640d5f0e809aaf1ce06480993b2128d43e3acccd558af74b4ce35458e3a`; both match, vant-hunts HEAD is `81857bb` on `theory/milestone7-2026-10-20`, and MECHANISM.md carries §12il. THEOREM.md (Steps 1, 2, 5, 6; Lemma 1; the Proposition; Corollaries 1 and 3) and the M7 documents' §1 were read for the definitions below.

**Known record discrepancy (noted, not edited):** MECHANISM.md §12il(2) summarises Theorem M7.2's proof with the sentence that an anchor-free curve "passes each of its decision cells once"; the final theorem in `M7_PARITY_REDUCTION.md` v4 restricts this to the decision cells its two cases use (a residual curve may itself be a lap-(i+3) fossil and pass a node-(11) cell twice, Case A using only the node-(7) cell). This milestone uses the qualified theorem's reading; the twin theorem itself is outside scope and nothing here depends on the sentence.

## 1. Representation choices and conversions

| manuscript object | Lean representation | notes |
|---|---|---|
| symbol σ(x) ∈ ℤ/4 | `Symbol := Fin 4`, `SymbolField := Cell → Fin 4` | THEOREM.md Step 1; `Cell = Int × Int` (existing) |
| parity σ mod 2 | `Parity := Fin 2`, `parity a = ⟨a.val % 2, _⟩` | `parity_add` proves additivity |
| rotor | `rotorOf a = if a.val < 2 then left else right` | THEOREM.md: L on {0, 1}, R on {2, 3} |
| frozen tiling 𝒯 | `tiling σ = rotorConfiguration (rotorOf ∘ σ)` | the existing `Tile.ofRotor (oddColour c)` table of Step 2; the tile depends on the rotor and the checkerboard colour, never on the symbol's parity |
| curves | the existing `Configuration.curveGraph` components (`CurveConnected`, `curveComponent`) | no new graph |
| entry edges | `entryB odd s`, `entryPair odd`; `isEntry_eq` proves `TruchetOrientation.isEntry ⟨x, s⟩ = entryB (oddColour x) s` | north/south at even cells, east/west at odd cells |
| "the entry side on s's arc" | `arcEntry odd t s = if entryB odd s then s else t.mate s` | each arc carries exactly one entry side (`arcEntry_entry`, `arcEntry_of_entry`, `arcEntry_pair`) |
| the axis edge (start state (0, N), midpoint m₀ = (0, −½)) | `axisEdge = ⟨(0, 0), .south⟩`; `axisEdge_midpoint : midpoint axisEdge = (0, −1)` (doubled coordinates) | THEOREM.md Corollary 3 |
| Γ_j, the origin curve | `OnGamma σ p := (tiling σ).CurveConnected axisEdge p` | the component of the axis edge |
| visit multiplicity c_j(x) ∈ {0, 1, 2} | `visitCount σ x` = number of entry sides of x on Γ(σ) (one per arc) | `visitCount_zero_iff`, `visitCount_one_iff`, `visitCount_two_iff` relate it to the four sides |
| (T2) σ_{j+1} = σ_j + c_j | `lapSymbols σ x = σ x + increment (visitCount σ x)` | `increment n = ⟨n % 4, _⟩` |
| visited set | `V : Cell → Bool`; `lapVisited σ V x = V x ∨ (visitCount σ x > 0)` | |
| exchanged cells F_j | `Exchanged σ x := rotorOf (lapSymbols σ x) ≠ rotorOf (σ x)` | derived, not assumed; `tiling_lap` shows the new tiling switches exactly these tiles |
| crossing counts t_j(e) | `Counters := LatticeHalfEdge → Nat`; `lapCounters σ t p = t p + [p ∈ Γ(σ)]` | abstract counters with the recurrence; see §5 |
| labels τ_j(e) | `Labels := LatticeHalfEdge → Fin 2`; `lapLabels σ τ p = τ p + [p ∈ Γ(σ)]` | the P0′ update |

Membership in Γ is a `Prop` on an infinite graph; the lap definitions use classical decidability (`open Classical`), so they are `noncomputable` and the kernel audit records `Classical.choice`, `propext`, `Quot.sound` only — the standard foundations already present throughout the project.

## 2. The certificate (definition)

```
structure Certificate (σ : SymbolField) (V : Cell → Bool) (o : Parity) where
  τ : Labels
  cross_consistent : ∀ p, τ (cross p) = τ p                       -- one label per physical edge
  arc_constant     : ∀ p, τ ((tiling σ).internal p) = τ p         -- constant along tile arcs
  cell_equation    : ∀ x, parity (σ x) = τ ⟨x, e₁(x)⟩ + τ ⟨x, e₂(x)⟩   -- (PI) on the two entry sides
  origin_label     : τ axisEdge = o                               -- the distinguished origin-curve label
  unvisited_zero   : ∀ x, V x = false → ∀ s, τ ⟨x, s⟩ = 0          -- zero through unvisited cells
```

This is the class-𝒜 certificate of the M7 preamble, except that "propagated through the laps" is not a clause of the definition: propagation is the theorem P0′ below. Proved relationships between edge labels and curve labels: `constant_on_connected` (equal labels on curve-connected half-edges), `curveLabel` (the well-defined label of a `CurveComponent`, a `Quotient.lift`), `curveLabel_component`, `label_eq_iff_curveLabel`; `cell_equation_arcs` turns (PI) into the manuscript's form "symbol parity = sum of the labels on the cell's two arcs" for any two sides on different arcs; `cell_identity_role` is the general cell identity with a known role-arc label.

## 3. The bounded lap (definition) and its derived local behaviour

The net effect of one lap is the tuple `(lapSymbols σ, lapVisited σ V, lapCounters σ t, lapLabels σ τ)` defined above from the symbol field alone. Derived, not assumed:

* `tiling_lap : tiling (lapSymbols σ) x = if Exchanged σ x then (tiling σ x).switch else tiling σ x` (with `tiling_lap_of`, `tiling_lap_of_not`): the new rotor/tile configuration is the switch of the exchanged cells, matching the existing `ExchangedCells.switchConfiguration` semantics pointwise (no finiteness of F is assumed or needed).
* `exchanged_iff : Exchanged σ x ↔ (visitCount σ x = 1 ∧ parity (σ x) = 1) ∨ visitCount σ x = 2`, with `exchanged_single_iff`, `exchanged_of_double`, `not_exchanged_of_zero`: the exchange rule in the three visit cases — a singly passed cell is exchanged iff its symbol is odd (Step 1 with Step 6), a doubly passed cell is exchanged (the net effect of Addendum 2(2)'s "exchanged exactly once"; the two intermediate states inside a lap are not modelled), an unvisited cell is not.
* `lapLabels_eq_counters_mod`: the label update is the counter recurrence modulo 2 whenever the labels are the counters' parities.

**Traversal premise.** The claim that the walker's lap j realises exactly this net update — Step 6 (a lap is one traversal of Γ_j, visiting exactly its cells with multiplicity c_j), the edge-crossing statement of record L2, and THEOREM.md's (T2) as actual dynamics — is NOT formalised; no "valid lap" structure assumes any of it, and neither certificate preservation nor the decision formulas is a field anywhere. Every result below is a statement about the bounded lap operation; its applicability to the walker is the explicit history bridge of §6.

## 4. Proved results (kernel-checked)

### P0′ — `Certificate.propagate`
`propagate : Certificate σ V o → Certificate (lapSymbols σ) (lapVisited σ V) (o + 1)` with `(C.propagate).τ = lapLabels σ C.τ` (`propagate_τ`), i.e. τ′(e) = τ(e) + [e ∈ Γ_j]. Its fields are the five required statements, each a separate theorem:

| manuscript item (M7 Lemma P0′) | Lean |
|---|---|
| compatibility with the new tile pairing; constancy along every new curve | `lapLabels_cross`, `lapLabels_arc_constant` (hence `constant_on_connected` for the new tiling) |
| preservation of (PI) | `lapLabels_cell_equation` |
| the next distinguished curve's label is j+1 mod 2 | `lapLabels_origin` (`τ′ axisEdge = o + 1`), `next_gamma_label` (every half-edge of Γ(σ′) carries o + 1) |
| zero through cells outside the updated visited set | `lapLabels_unvisited` (via `lapVisited_false_iff`) |
| a cell passed twice by the next distinguished curve has even symbol | `next_doubly_passed_even` |

Visit cases handled explicitly: `exchanged_uniform` proves that at an exchanged cell all four updated labels equal o + 1, treating the doubly passed case (all four half-edges on Γ, label o, shifted) and the singly passed exchanged case (the companion arc already carries o + 1 by the flip law); the unexchanged case keeps the tile and shifts both ends of each arc equally. The flip-law consequences are derived from the symbol and certificate equations: `flip_law_fst`/`flip_law_snd` — at a singly passed cell, `Exchanged σ x ↔ τ(other arc) = o + 1`. The common distinguished edge identifying the next origin curve is `axisEdge` itself: `onGamma_axis` (it lies on Γ(σ) for every σ), so the next distinguished curve is again the component of the axis edge, as THEOREM.md's Corollary 3 ("the axis edge lies on Γ_i") requires; no reflection or BAς certificate enters.

Iterated: `Certificate.propagateIter k C : Certificate (lapIter k σ) (visitedIter k σ V) (originIter k o)` with `originIter_eq : originIter k o = o + natParity k` and `propagateIter_τ`.

### P1 — transport through untouched cells
`Untouched σ x := visitCount σ x = 0` (`untouched_iff`: no side of x on Γ). One lap: `untouched_symbol` (symbol unchanged), `untouched_tile` (tile unchanged; also `untouched_not_exchanged`), `untouched_counters` (each of the four abstract counters unchanged), `untouched_labels` (each of the four labels unchanged), `untouched_visited`. Finite interval (`UntouchedDuring σ k x`: untouched at stages 0, …, k−1; `untouchedDuring_succ_iff`, `untouchedDuring_mono`): `iter_symbol`, `iter_tile`, `iter_counters`, `iter_labels`, `iter_visited`, `Certificate.iter_label`, and the manuscript's P1(c) as `Certificate.iter_curveLabel`: the initial and final curve labels through each arc of the cell agree, stated for the components of the two tilings (`(C.propagateIter k).curveLabel ((tiling (lapIter k σ)).curveComponent ⟨x, s⟩) = C.curveLabel ((tiling σ).curveComponent ⟨x, s⟩)`) — the components are not assumed equal as sets. `iter_labels` is the parity statement; `iter_counters` is the count statement for the abstract counters, not for the walker's history counts (§6).

### The affine decision formulas
Role labels, derived (not assumed) from the lap parity, the exchange rule and the certificate: `companion_label (C : Certificate σ V 1) … : C.τ ⟨x, u⟩ = 0` — at a return with origin label 1 (an odd lap), a singly passed cell exchanged by the lap has label 0 on its other arc; `fossil_label (C : Certificate σ V 0) … : C.τ ⟨x, u⟩ = 1` for an even lap. Then, with `C : Certificate σ V 1` the certificate at the odd return T_i, `lapIter k σ` the state T_{i+k}, and the T_{i+2}/T_{i+3} certificates `C.propagateIter 2` (origin 1) and `C.propagateIter 3` (origin 0):

```
theorem node7_formula (C : Certificate σ V 1) (y : Cell) (hy : UntouchedDuring σ 3 y)
    (x : Cell) (hx1 : visitCount (lapIter 2 σ) x = 1) (hx : Exchanged (lapIter 2 σ) x)
    (u : Side) (hu : ¬ OnGamma (lapIter 2 σ) ⟨x, u⟩)
    (a : Side) (hinc : (tiling (lapIter 2 σ)).CurveConnected ⟨x, u⟩ ⟨y, a⟩)
    (b : Side) (hb : b ≠ a) (hb' : b ≠ (tiling σ y).mate a) :
    parity (lapIter 3 σ y) = C.τ ⟨y, b⟩                      -- p′(y) = τ_i(K_i(b_y))

theorem node11_formula (C : Certificate σ V 1) (z : Cell) (hz : UntouchedDuring σ 3 z)
    (w : Cell) (hw1 : visitCount (lapIter 3 σ) w = 1) (hw : Exchanged (lapIter 3 σ) w)
    (u : Side) (hu : ¬ OnGamma (lapIter 3 σ) ⟨w, u⟩)
    (f : Side) (hinc : (tiling (lapIter 3 σ)).CurveConnected ⟨w, u⟩ ⟨z, f⟩)
    (b : Side) (hb : b ≠ f) (hb' : b ≠ (tiling σ z).mate f) :
    parity (lapIter 2 σ z) = 1 + C.τ ⟨z, b⟩                  -- π′(z) = 1 + τ_i(K_i(b_z))
```

Hypotheses made explicit: the times (laps i, i+1, i+2 are `lapIter 1, 2, 3`), the unchanged-cell hypotheses (`UntouchedDuring σ 3`: the decision cell is off Γ_i, Γ_{i+1}, Γ_{i+2}), the role incidence (the role arc `a`, resp. `f`, is curve-connected in the tiling of T_{i+2}, resp. T_{i+3}, to the other arc `u` of the site `x`, resp. `w`, a cell passed once by Γ_{i+2}, resp. Γ_{i+3}, and exchanged by that lap — the definition of an attached companion, resp. fossil), and the other arc `b` of the decision cell (any side off the role arc's tile arc). `node7_decides_exchange` adds the M6 reading of p′: if y is passed once by Γ_{i+3}, lap i+3 exchanges y iff τ_i(K_i(b_y)) = 1. The residual convention is preserved verbatim by the shapes: an external source supplying τ_i(K_i(b)) yields p′ as that value and π′ as its complement; nothing here eliminates the source B, caches anything, or says anything about the residual on R.

## 5. Verification evidence

`sh scripts/verify_parity.sh` (new entry point): `lake build` (root library), `lake build TurmiteLean.Parity.All`, `lake env lean` on each of the seven Parity files, the generated statement probe (`scripts/parity/generate_parity_statement_checks.py` → `scripts/parity/TheoremStatements.lean`), the kernel audit `scripts/parity/KernelAudit.lean` (aborts on any axiom-level project declaration), the placeholder scan (no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` in the new sources), and the existing `scripts/verify_preserved_milestones.py`. Result: PASS — 132 named declarations, 215 audited constants, every dependency within {`propext`, `Classical.choice`, `Quot.sound`}; "Preserved all 548 baseline named signatures and 1198 kernel dependency records". Evidence: [kernel_axiom_audit.txt](parity_certificate_evidence/kernel_axiom_audit.txt), [theorem_statements.txt](parity_certificate_evidence/theorem_statements.txt), [toolchain.txt](parity_certificate_evidence/toolchain.txt) (Lean 4.34.1, Lake 5.0.0; no new dependency).

The repository's existing full check `sh scripts/verify.sh` was also run after the milestone ([existing_verify_sh_output.txt](parity_certificate_evidence/existing_verify_sh_output.txt)): 738 project declarations, 1552 audited constants, preservation of the C2 baseline, and it changed no tracked file (`docs/theorem_statements.txt` and `docs/kernel_axiom_audit.txt` regenerated byte-identically; `git diff` empty). The root `TurmiteLean.lean` does not import the Parity modules, so the archived milestones' environments are unchanged; the Parity root is `TurmiteLean/Parity/All.lean`, built by the new script (the Phase 2/3 pattern).

## 6. Unformalised bridges and limitations (explicit)

1. **The walker/history bridge.** That the walker's lap j is the bounded lap operation of §3 (Step 6 and (T2) as dynamics; the edge-crossing statement of record L2; the identification of `Counters` with the actual crossing counts t_j and of `labels` with t_j mod 2) is not formalised. The abstract counters only follow the recurrence; `lapLabels_eq_counters_mod` connects the two updates modulo 2 but says nothing about the walker.
2. **Reachability and the class.** Certificates are assumed as inputs (class 𝒜); that a block-aligned return carries the crossing-parity certificate (THEOREM.md Lemma 1, the Proposition, Corollaries 1 and 3, Addendum 1) is not formalised, nor is H1-as-traversal. `next_doubly_passed_even` proves H1's conclusion for the bounded operation.
3. **Intermediate states.** The lap is modelled as a net update; "a doubly passed cell is exchanged exactly once" is formalised as the net exchange, not as a statement about the two visits.
4. **The M6 decision domains.** The hypotheses of `node7_formula`/`node11_formula` (the decision cell off (K2); its role arc on a companion/fossil attached at the named lap; its other arc) are stated directly; the M6 transducer, its nodes, (K2), Π_{i+2} and the extraction of the roles from a configuration are not formalised, and nothing claims the transducer is.
5. **Out of scope by instruction:** Theorem M7.2 (the twin), Lemma P3, the anchor search, the residual input B and its cache, finiteness of curves, the BAς axis anchor.

## 7. Remaining work

* Formalise the traversal bridge (Step 6 with H1 ⇒ the net lap update; L2's crossing statement; counters = history counts) so that the certificate class is derived for block-aligned returns rather than assumed.
* Lemma P2 (the anchors), Theorem M7.1, and Lemma P3 on this model; then the twin theorem's three parts, which need an input-indistinguishability framework.
* Connect `Exchanged` to the existing finite `ExchangedCells` machinery (an explicit finite list) under a finiteness hypothesis on Γ, to reuse the archived reconstruction results.
* Decision-domain extraction: define Π_{i+2}, the sites and the attached curves from a configuration and derive the hypotheses of the node theorems from M6's node structure.
