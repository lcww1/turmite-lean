# M6 decision-domain extraction milestone — correspondence report

Status: **COMPLETE within its bounded scope.** M6's two unknown decision domains are defined by their own conditions at exact times from the actual return states, their formula-theorem hypotheses are derived from membership alone, and the node-(7′) and node-(11′) formulas are proved on actual crossing history for every block-aligned start and odd return. No empirical execution occurred; the frozen validator was neither imported nor executed, only read.

Branch `lean/decision-domains-2026-10-21` from the reviewed baseline `c298b21`. The instruction is recorded verbatim in [decision_domain_instruction_verbatim.md](decision_domain_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched.

## 1. Sources

* M6_DEPENDENCY_GRAPH.md §0 (the state D₂′(i), lines 9–13; (K1)/(K2), line 11), node (2) (lines 23–27: p on cells(Γ_{i+1}), cells(Γ_i) ∖ cells(Γ_{i+1}) and Π_i), nodes (7) and (11) (lines 43, 63: "by (K2)" on cells(Γ_i) ∪ cells(Γ_{i+1}) ∪ Π_i), the fresh-parity row (line 80).
* M7_PARITY_REDUCTION.md v4 §1.3 (line 27, the decision cells and their one unknown) and (DC).
* The frozen validator `results/theory/milestone6/2026-10-19/m6_transport_validate.py`, by static inspection only: the (K2) domain `k2 = cells0 ∪ cells1 ∪ pi` (line 429), the (K2) recovery rules (lines 189–194: on Γ_{i+1} `[c1 = 1 ∧ y ∉ F1]`, on Γ_i `[c0 = 1 ∧ y ∉ F0]`, on Π_i the stored π — these recover σ_{i+2} mod 2, see §3), the `Q_par` refusal inside (K2) (line 130), and the extracted fields (lines 266–268).

## 2. Definitions (`TurmiteLean/Parity/Companions.lean`, `TurmiteLean/Parity/DecisionDomains.lean`)

Stage fields `lapIter j σ₀` are the actual symbols at the j-th return (`W_returnTime`). All objects are defined from geometric incidence and the exchange rule; no parity label enters.

| manuscript object | Lean |
|---|---|
| cells(Γ_j), c_j(x) | `GammaCells σ₀ j x := GammaCell (lapIter j σ₀) x`; `passCount σ₀ j x := visitCount (lapIter j σ₀) x` |
| F_j | `ExchangeSet σ₀ j x := Exchanged (lapIter j σ₀) x` |
| singly passed exchanged site of lap j with a side of its other arc | `SiteAt σ₀ j x u := AttachedAt (lapIter j σ₀) x u`, where `AttachedAt σ x u := visitCount σ x = 1 ∧ Exchanged σ x ∧ ¬ OnGamma σ ⟨x, u⟩` |
| companion attached by lap j through a site's other arc, in the T_j tiling | `AttachedArcs σ₀ j p := OnCompanion (lapIter j σ₀) p`, where `OnCompanion σ p := ∃ x u, AttachedAt σ x u ∧ (tiling σ).CurveConnected ⟨x, u⟩ p`; cells `AttachedCells` |
| A_i, Φ_i, A_{i+2}, Φ_{i+2} (odd i) | `AttachedArcs σ₀ i`, `AttachedArcs σ₀ (i+1)`, `AttachedArcs σ₀ (i+2)`, `AttachedArcs σ₀ (i+3)` — companions attached at laps i, i+1, i+2, i+3 in the tilings T_i, T_{i+1}, T_{i+2}, T_{i+3} |
| Π_i = cells(Φ_i) ∖ (cells(Γ_i) ∪ cells(Γ_{i+1})) | `PiDomain σ₀ i x := AttachedCells σ₀ (i+1) x ∧ ¬ GammaCells σ₀ i x ∧ ¬ GammaCells σ₀ (i+1) x` (the stored superset; not intersected with Γ_{i+2}, not U_i) |
| K2_i = cells(Γ_i) ∪ cells(Γ_{i+1}) ∪ Π_i | `K2 σ₀ i x`; `K2_iff` proves equality with cells(Γ_i) ∪ cells(Γ_{i+1}) ∪ cells(Φ_i) |
| D₂′(i) projection | `StoredProjection σ₀ i` with fields G0, c0, F0, att, G1, c1, F1, fos, N on dom(N_i) = K2_i ∪ neighbours (`NDomain`), π on Π_i only (`{x // PiDomain σ₀ i x} → Parity`); `storedProjection` is its instance from the stage states — no full symbol field, no global labels |

A companion may pass a site twice and two arcs of a cell may lie on one component; both arcs of a cell may be fossil arcs; no uniqueness is imposed anywhere (`OnCompanion` is existential in the site).

## 3. Geometric and untouchedness facts (proved)

* `site_sides`: at a singly passed exchanged site every half-edge off the origin curve lies on the attached companion.
* **One-lap confinement** `onGamma_lap_confined : OnGamma (lapSymbols σ) p → OnGamma σ p ∨ OnCompanion σ p` — proved directly by induction on curve connectivity through the pointwise tile switch `tiling_lap`: at an exchanged cell every half-edge lies on Γ (doubly passed) or on Γ or the attached companion (singly passed), at an unexchanged cell the tile is unchanged. No finiteness, termination, STAR premise or segment lemma is used; no Phase-3 result is reused. Corollaries `gammaCell_lap_confined`, `gamma_lap_arc_on_companion`, and `gammaCells_succ_subset : GammaCells σ₀ (j+1) x → GammaCells σ₀ j x ∨ AttachedCells σ₀ j x` — for j = i+1 this is cells(Γ_{i+2}) ⊆ cells(Γ_{i+1}) ∪ cells(Φ_i).
* `untouched_of_not_K2 : ¬ K2 σ₀ i y → ¬ GammaCells σ₀ (i+2) y → UntouchedDuring (lapIter i σ₀) 3 y` (from `not_gammaCell_iff` and `lapIter_add`); `tile_unchanged_of_untouched` (P1's `iter_tile`): the tile of a decision cell is the same at T_i and T_{i+3}, so "the other arc" is time-independent.
* `parity_on_gamma` and `parity_recovered : K2 σ₀ i x → parity (lapIter i σ₀ x) = recoveredParity σ₀ i (storedProjection σ₀ i) x`: the T_i symbol parity on K2_i is recovered from c0/F0 (singly passed: the exchange indicator; doubly passed: 0 by H1 at T_i), from c1/F1 on cells(Γ_{i+1}) off Γ_i (the symbol is unchanged through lap i), and from π on Π_i. The validator's (K2) rules (lines 189–194) recover σ_{i+2} mod 2 instead, which differs from the T_i parity by the pass counts c_i + c_{i+1} mod 2; that T_{i+2} form is not proved here.

## 4. The decision domains and the extraction theorems (proved)

```
def Node7Domain σ₀ i y := passCount σ₀ (i+3) y = 1 ∧ ¬ GammaCells σ₀ (i+2) y ∧ ¬ K2 σ₀ i y
def Node11Domain σ₀ i z := PiDomain σ₀ (i+2) z ∧ ¬ K2 σ₀ i z
```

— M6's own conditions (y on Γ_{i+3} passed once, off cells(Γ_{i+2}), off K2_i; z ∈ Π_{i+2} = cells(Φ_{i+2}) ∖ (cells(Γ_{i+2}) ∪ cells(Γ_{i+3})) with Φ_{i+2} the lap-(i+3) fossils, off K2_i). No conclusion is inserted into a domain.

`node7_extract : Node7Domain σ₀ i y → UntouchedDuring (lapIter i σ₀) 3 y ∧ ∃ a, OnGamma (lapIter (i+3) σ₀) ⟨y, a⟩ ∧ ∃ x u, SiteAt σ₀ (i+2) x u ∧ (tiling (lapIter (i+2) σ₀)).CurveConnected ⟨x, u⟩ ⟨y, a⟩` — untouchedness during laps i, i+1, i+2; a role arc of y on Γ_{i+3}; by the confinement lemma at σ_{i+2} and y ∉ cells(Γ_{i+2}), that arc lies on a lap-(i+2) attached companion, with its exchanged singly passed site and the curve-incidence witness. `node7_role_arc` gives the same for every arc of y on Γ_{i+3}. The other arc: any side b with `b ≠ a ∧ b ≠ (tiling (lapIter (i+3) σ₀) y).mate a`, which exists (`exists_other_side`) and transfers to T_i by `tile_unchanged_of_untouched`.

`node11_extract : Node11Domain σ₀ i z → UntouchedDuring (lapIter i σ₀) 3 z ∧ ¬ GammaCells σ₀ (i+3) z ∧ ∃ f x u, SiteAt σ₀ (i+3) x u ∧ (tiling (lapIter (i+3) σ₀)).CurveConnected ⟨x, u⟩ ⟨z, f⟩` — untouchedness, avoidance of Γ_{i+3}, and a fossil arc of z with its lap-(i+3) site witness; `node11_has_fossil_arc`. The other arc b may itself be a fossil arc (C2); nothing excludes it.

## 5. The formulas on actual history (proved)

With `oddCertificate σ₀ hb i hi := (stageCertificate σ₀ hb i).castOrigin (originIter_odd i hi) : Certificate (lapIter i σ₀) … 1` (origin label 1 for odd i) and `historyParity σ₀ hb i p := ⟨(W σ₀ (returnTime σ₀ _ i)).counters p % 2, _⟩` (`oddCertificate_τ`: the certificate's label is the actual crossing parity, by `stageCertificate_eq_history`):

```
theorem node7_history (σ₀) (hb : BlockAligned σ₀) (i) (hi : i % 2 = 1) (y) (h : Node7Domain σ₀ i y)
    (a) (ha : OnGamma (lapIter (i+3) σ₀) ⟨y, a⟩) (b) (hb1 : b ≠ a) (hb2 : b ≠ (tiling (lapIter (i+3) σ₀) y).mate a) :
    parity (lapIter (i+3) σ₀ y) = historyParity σ₀ hb i ⟨y, b⟩

theorem node7_exchange_history (… same …) : ExchangeSet σ₀ (i+3) y ↔ historyParity σ₀ hb i ⟨y, b⟩ = 1

theorem node11_history (σ₀) (hb) (i) (hi : i % 2 = 1) (z) (h : Node11Domain σ₀ i z)
    (f) (hf : AttachedArcs σ₀ (i+3) ⟨z, f⟩) (b) (hb1 : b ≠ f) (hb2 : b ≠ (tiling (lapIter (i+3) σ₀) z).mate f) :
    parity (lapIter (i+2) σ₀ z) = 1 + historyParity σ₀ hb i ⟨z, b⟩
```

— p′(y) = the crossing parity at T_i of y's other arc, with the F_{i+3}-membership reading; π′(z) = 1 + the crossing parity at T_i of z's other arc. The proofs instantiate `node7_formula`/`node11_formula` with the extracted witnesses, handling the index shifts by `lapIter_add` (`lapIter (i+k) σ₀ = lapIter k (lapIter i σ₀)`), the origin cast by `originIter_odd`, and the unchanged tile by `tile_unchanged_of_untouched`. `node7_history_blank`, `node11_history_blank` instantiate σ₀ = 0. The class is exactly the actual returns of block-aligned starts; nothing is promoted to arbitrary class-𝒜 configurations.

## 6. Verification evidence

The verifier's protected list now also covers `docs/verification_path_check_evidence` and `docs/return_induction_evidence`; the relevant refusals were retested on a scratch replica ([refusal_rehearsal_log.txt](decision_domain_evidence/refusal_rehearsal_log.txt): the two new archives, with trailing slash, dot-path, absolute and symlink aliases, a descendant through a symlink, an archive descendant, an earlier archive and an existing destination — ten refusals with status 2, no build invoked, the replica unchanged). The statement generator now tracks `section` scopes.

`EVIDENCE=docs/decision_domain_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](decision_domain_evidence/verify_parity_output.txt)): PASS — root build, the Parity root (sixteen modules), each module compiled with `lake env lean`, the statement probe ([theorem_statements.txt](decision_domain_evidence/theorem_statements.txt)), 561 audited constants with dependencies only within {`propext`, `Classical.choice`, `Quot.sound`} ([kernel_axiom_audit.txt](decision_domain_evidence/kernel_axiom_audit.txt)), no placeholder token in the 18 Lean sources, and the existing `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `sh scripts/verify.sh` also passes ([existing_verify_sh_output.txt](decision_domain_evidence/existing_verify_sh_output.txt)) and changes no tracked file. No existing declaration was edited; the five earlier evidence archives are byte-identical to the baseline.

## 7. Remaining gaps

* The full M6 transducer — its nodes as computations, the query policy, the causal implementation, the oracles — is not formalised; this milestone extracts the two decision contexts semantically from the actual states.
* The (K2) recovery of σ_{i+2} mod 2 (the validator's form) is not proved; the T_i parity on K2_i is.
* The residual input B is untouched: on the node domains the formulas express the decisions through the T_i crossing parity of the other arc, which the transducer still has to obtain (anchor or residual bit); nothing here removes B, establishes closure or necessity on R, or concerns the twin theorem, the anchor search, trajectory dilation or Addendum 4.
