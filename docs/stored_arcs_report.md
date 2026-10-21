# Faithful stored-arc geometry, K1 rotor recovery and domain-restricted lookups — correspondence report

Status: **COMPLETE within its bounded scope** (written 2026-10-21 14:03 BST). The frozen validator's (cell, corner) arcs are represented faithfully; a refined record carries the four registered arc collections and erases to the existing observable record, with the realisation relation identifying the stored arcs with the registered arcs of the actual T_i and T_{i+1} tilings; the K1 tile and rotor recovery is proved on the whole material for every realising block-aligned return, at T_i and, through F0 and F1, at T_{i+1} and T_{i+2}; the geometry and visitedness lookups with oracles typed on the cells outside the material and outside dom(N) are proved correct against the actual return state, with the no-flip facts that justify the T_i oracle through the first two lap updates. No empirical execution occurred; the frozen validator was read statically, never imported or executed. Every proof is kernel-checked (§8).

Branch `lean/stored-arcs-2026-10-21` from the reviewed baseline `fcd1b94`. The instruction is recorded verbatim in [stored_arcs_instruction_verbatim.md](stored_arcs_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched; no earlier commit was amended; nothing was pushed. No existing definition or theorem statement was changed (§1 records the comment-only edits).

## 1. Clarifications of the existing representation and timing (comment-only edits)

* **The four curve fields of `ObservableState` are half-edge membership predicates**, not arcs. A predicate records which half-edges lie on the stored curves; when all four sides of a cell occur in one predicate — a cell passed twice by Γ_i, or carrying two arcs of one companion collection — it does not by itself say how the four sides pair into two arcs. The frozen validator stores arcs as (cell, corner) pairs (`m6_transport_validate.py` line 153: `arcs_of(cell) = [(cell, k) for k in cut_corners(cell, rotor)]`; lines 155–156, 199 read arcs by `(cell, corner)`). Timing: G0, c0, F0, att describe T_i; G1, c1, F1, fos describe T_{i+1}; N and π are at T_i. **Proved scope**: every theorem of `Observable.lean` and `Anchors.lean` reads these fields only through membership tests at named half-edges (the domain tests, the arc tests `G1 ⟨w, k⟩` and `fos ⟨w, k⟩`), which is all the parity-recovery and anchor results need; none of them recovers a tile or a rotor from the predicates and none claimed to. Whether the complete observable record is sufficient for the tiles is neither assumed nor claimed here: the faithful geometry is established from the refined record (§3), whose erasure is the observable record. The module docstring of `Observable.lean` now says this (comment only).
* **The B3 comments of `Anchors.lean` corrected**: the relevant fossil arcs satisfy `OnCompanion (lapSymbols σ) ⟨w, k⟩` — a companion attached by the lap of `lapSymbols σ`, in the tiling of `lapSymbols σ` (for σ = T_i with i odd: the even lap i+1, a fossil of Φ_i in the T_{i+1} tiling) — not `OnCompanion σ`. The two docstrings (`anchor_fossil_arc`, `anchor_fossil_other`) said "attached by the lap of σ" and "a fossil cell off Γ(σ)"; the hypotheses themselves were always `OnCompanion (lapSymbols σ)` / `CompanionCell (lapSymbols σ)`. No statement changed; the diff of both modules is comment-only (verified line by line).

The historical reports and the seven evidence archives are preserved byte-for-byte.

## 2. Sources

* M6_DEPENDENCY_GRAPH.md §0: the stored fields (line 9); **(K1)** and the material M_i = cells(Γ_i) ∪ cells(A_i) ∪ cells(Γ_{i+1}) ∪ cells(Φ_i) with the precedence "a Γ_i cell its Γ_i arc; a companion cell off Γ_i its companion arc — both 𝒯_i arcs; a fossil cell or a Γ_{i+1}-only cell off Γ_i is off F_i ⊆ cells(Γ_i), so its stored 𝒯_{i+1} arc is its 𝒯_i arc; one arc fixes the tile" and "hence by (T1) the 𝒯_{i+1} rotor and the 𝒯_{i+2} rotor at every cell of M_i (flipped on F_i, then on F_{i+1})" (line 11); (K3) dom(N_i) (line 11); nodes (5), (9) where a traversal leaves the material and reads a rotor (lines 31–37, 54–56).
* M7_PARITY_REDUCTION.md v4 §4 (lines 75–79): the initial state, the (K1) rotors on the material and ρ_{i+2} = r_i ⊕ [F_i] ⊕ [F_{i+1}]; "Oracles and their domains": Q_rot(c) permitted only for c ∉ M_i ("no flip outside the material through lap i+2: F_i ∪ F_{i+1} ∪ F_{i+2} ⊆ M_i"), Q_vis(u) only for u ∉ dom(N_i).
* THEOREM.md Step 2 through the existing `Tile.ofRotor` (the checkerboard-twisted rotor table) and `Tile.corner`.
* The existing Lean reports ([anchor_recovery_report.md](anchor_recovery_report.md), [decision_domain_report.md](decision_domain_report.md)).

## 3. The faithful representation (`TurmiteLean/Parity/StoredArcs.lean`)

```
structure StoredArc where cell : Cell; corner : Corner          -- the frozen (cell, corner)
def cornerTile : Corner → Tile        -- NE, SW ↦ neSw; NW, SE ↦ nwSe
def cornerHasSide : Corner → Side → Bool   -- the two sides joined by the arc at the corner
def StoredArc.has (a) (p : LatticeHalfEdge) : Prop := p.cell = a.cell ∧ cornerHasSide a.corner p.side = true
def rotorOfTile (odd : Bool) : Tile → Rotor   -- the inverse of the existing Tile.ofRotor
def arcsOf (T : Configuration) (P : LatticeHalfEdge → Prop) : ArcSet := fun a => ∃ s, P ⟨a.cell, s⟩ ∧ a.corner = (T a.cell).corner s
def arcHalfEdges (A : ArcSet) (p) : Prop := ∃ a, A a ∧ a.has p     -- erasure
def HasArc (A : ArcSet) (x : Cell) : Prop := ∃ c, A ⟨x, c⟩          -- the cells of a collection
```

The corner facts: `corner_tile : cornerTile (t.corner s) = t`, `hasSide_corner_iff : cornerHasSide (t.corner s) s' ↔ s' = s ∨ s' = t.mate s`, `corner_of_hasSide` (a corner is the corner of its own tile's arc through either of its sides); the rotor convention: `ofRotor_rotorOfTile`, `rotorOfTile_ofRotor`, `rotorOfTile_tiling : rotorOfTile (oddColour x) (tiling σ x) = rotorOf (σ x)`, and (T1) for rotors, `rotorOf_lapSymbols : rotorOf (lapSymbols σ x) = if Exchanged σ x then switchRotor (rotorOf (σ x)) else rotorOf (σ x)`.

**Erasure/correspondence**: `arcHalfEdges_arcsOf (T) (P) (hP : MateClosed T P) (p) : arcHalfEdges (arcsOf T P) p ↔ P p` — the erasure of the registered arcs of a mate-closed half-edge set is the set (`onGamma_mateClosed`, `onCompanion_mateClosed`); `hasArc_arcsOf_iff`, `hasArc_iff_arcCells` (a cell carries a registered arc iff it carries a half-edge of the erasure).

**The refined record**:

```
structure StoredArcState where
  arcs0 : ArcSet      c0 : Cell → Nat   F0 : Cell → Prop   arcsAtt : ArcSet
  arcs1 : ArcSet      c1 : Cell → Nat   F1 : Cell → Prop   arcsFos : ArcSet
  N : {x // ObsN (arcHalfEdges arcs0) (arcHalfEdges arcs1) (arcHalfEdges arcsFos) x} → Bool
  π : {x // ObsPi (arcHalfEdges arcs0) (arcHalfEdges arcs1) (arcHalfEdges arcsFos) x} → Parity
def StoredArcState.erase (R) : ObservableState    -- G0 := arcHalfEdges R.arcs0, att, G1, fos likewise; the rest carried over
```

No rotor field, no gate-only payload (T0, T1, G1_tiling), no start, history, tiling or label in the type. The partial fields live on the domains derived from the erased arcs, so the erasure is literally the observable record (the N and π fields are the same functions).

**Realisation by the permitted stored arcs** (identifies stored data only; assumes nothing about decoders):

```
structure RealisesArcs (R : StoredArcState) (σ₀ : SymbolField) (i : Nat) : Prop where
  arcs0 : R.arcs0 = arcsOf (tiling (lapIter i σ₀)) (OnGamma (lapIter i σ₀))               -- T_i tiling
  arcsAtt : R.arcsAtt = arcsOf (tiling (lapIter i σ₀)) (OnCompanion (lapIter i σ₀))       -- T_i tiling
  arcs1 : R.arcs1 = arcsOf (tiling (lapIter (i+1) σ₀)) (OnGamma (lapIter (i+1) σ₀))       -- T_{i+1} tiling
  arcsFos : R.arcsFos = arcsOf (tiling (lapIter (i+1) σ₀)) (OnCompanion (lapIter (i+1) σ₀)) -- T_{i+1} tiling
  c0, F0, c1, F1 : the stage counts and exchange sets;  N : the visited set at T_i on dom(N);  π : the T_i symbol parity on Π
theorem RealisesArcs.erase_realises : RealisesArcs R σ₀ i → Realises R.erase σ₀ i
```

`observeArcs σ₀ i` is the refined record of the actual return; `observeArcs_realises`, `observeArcs_erase_realises : Realises (observeArcs σ₀ i).erase σ₀ i` (so every parity and anchor theorem of the previous milestones applies to its erasure), and `observeArcs_actual` states that its arc collections are the registered arcs of the ACTUAL return tilings `(W σ₀ T_i).symbols` and `(W σ₀ T_{i+1}).symbols` along the actual curves, its counts and exchange sets those of the actual symbols, N the actual visited set, π the actual parity.

## 4. K1 from the stored arcs (proved)

```
def StoredArcState.Material (R) (x) : Prop := HasArc R.arcs0 x ∨ HasArc R.arcsAtt x ∨ HasArc R.arcs1 x ∨ HasArc R.arcsFos x
noncomputable def tileFrom (A : ArcSet) (x : Cell) : Option Tile := if h : HasArc A x then some (cornerTile (Classical.choose h)) else none
noncomputable def StoredArcState.recoverTile (R) (x) : Option Tile :=
  if HasArc R.arcs0 x then tileFrom R.arcs0 x else if HasArc R.arcsAtt x then tileFrom R.arcsAtt x
  else if HasArc R.arcs1 x then tileFrom R.arcs1 x else if HasArc R.arcsFos x then tileFrom R.arcsFos x else none
noncomputable def recoverRotor (R) (x) := (R.recoverTile x).map (rotorOfTile (oddColour x))
noncomputable def recoverRotor1 (R) (x) := (R.recoverRotor x).map (fun r => if R.F0 x then switchRotor r else r)
noncomputable def recoverRotor2 (R) (x) := (R.recoverRotor1 x).map (fun r => if R.F1 x then switchRotor r else r)
```

`material_iff_cells`: M = cells(G0) ∪ cells(att) ∪ cells(G1) ∪ cells(fos) of the erasure; `RealisesArcs.material_iff`: for a realising record M is M_i = cells(Γ_i) ∪ cells(A_i) ∪ cells(Γ_{i+1}) ∪ cells(Φ_i). M, K2 and dom(N) remain distinct definitions; `k2_subset_material : R.erase.K2Dom x → R.Material x` (dom(N) is not contained in M: it adds the 4-neighbours). Off M every recovery returns `none` (`recoverTile_none`, `recoverRotor_none`, …).

* **A valid stored arc determines its tile and rotor**: `arc_tile : arcsOf T P ⟨x, c⟩ → cornerTile c = T x`; `arc_rotor : arcsOf (tiling σ) P ⟨x, c⟩ → rotorOfTile (oddColour x) (cornerTile c) = rotorOf (σ x)`.
* **Consistency**: `arcsOf_consistent` (two registered arcs of one tiling at one cell — a cell carrying both arcs included — have the same tile); `tileFrom_eq` (a locally consistent collection answers its common tile whichever arc is chosen); `tileFrom_arcsOf : tileFrom (arcsOf T P) x = if HasArc (arcsOf T P) x then some (T x) else none`. Overlaps between the four collections, for a realising record: `arcs0_att_overlap` (a site: Γ_i and A_i both answer the T_i tile), `arcs1_fos_overlap` (Γ_{i+1} and Φ_i both answer the T_{i+1} tile), and the **next-time candidates reconciled through F0**: `next_candidate_reconciled : HasArc R.arcs1 x → tileFrom R.arcs1 x = some (if R.F0 x then (tiling (lapIter i σ₀) x).switch else tiling (lapIter i σ₀) x)` (likewise `next_fossil_reconciled`) — on a cell of Γ_i the T_{i+1} candidate is the current tile switched exactly on F0; off Γ_i it is the current tile (`next_candidate_off_gamma`, by untouchedness: `tile_next_of_not_gamma`).
* **K1 on the material** (the precedence of the manuscript: G0, att first — current-tiling arcs; then G1, fos — next-tiling arcs, justified off Γ_i by untouchedness, the only place they are reached):
  `RealisesArcs.recoverTile_eq : R.Material x → R.recoverTile x = some (tiling (lapIter i σ₀) x)`,
  `RealisesArcs.recoverRotor_eq : R.Material x → R.recoverRotor x = some (rotorOf (lapIter i σ₀ x))`,
  `RealisesArcs.recoverRotor1_eq : … = some (rotorOf (lapIter (i+1) σ₀ x))`, `recoverRotor2_eq : … = some (rotorOf (lapIter (i+2) σ₀ x))`,
  and `recoverRotor_actual` stating all three against the actual return states `(W σ₀ T_i)`, `(W σ₀ T_{i+1})`, `(W σ₀ T_{i+2})`.
* **Extensionality**: `rotor_ext` — two actual returns realising the same refined record have equal rotors on M at the three stages.

Information dependencies: `recoverTile` reads the four arc collections at x (membership and one registered corner); `recoverRotor` adds the checkerboard colour of x; `recoverRotor1`, `recoverRotor2` add F0(x), F1(x). Nothing else.

## 5. Lawful lookups (`TurmiteLean/Parity/Lookups.lean`)

```
noncomputable def materialRotor (R) (x) (h : R.Material x) : Rotor := rotorOfTile (oddColour x) ((R.recoverTile x).get _)
noncomputable def rotorLookup (R) (oracle : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) : Rotor :=
  if h : R.Material x then R.materialRotor x h else oracle ⟨x, h⟩          -- rotorLookup1 / rotorLookup2 with materialRotor1 / materialRotor2
noncomputable def visitedLookup (S : ObservableState) (oracle : {u : Cell // ¬ S.NDom u} → Bool) (u : Cell) : Bool :=
  if h : S.NDom u then S.N ⟨u, h⟩ else oracle ⟨u, h⟩
def RotorOracleCorrect σ₀ hb i R o : Prop := ∀ c, o c = rotorOf ((W σ₀ T_i).symbols c.val)
def VisOracleCorrect σ₀ hb i S o : Prop := ∀ u, o u = (W σ₀ T_i).visited u.val
```

The oracle argument types restrict the geometry oracle to cells outside M and the visitedness oracle to cells outside dom(N): a stored cell cannot even be passed to an oracle. The branch is selected by the record's own domain test; oracle correctness is a separate premise. Proved:

* branch equations `rotorLookup_material`, `rotorLookup_oracle` (and for lookups 1, 2), `visitedLookup_stored`, `visitedLookup_oracle`;
* **correctness against the actual T_i configuration**: `RealisesArcs.rotorLookup_correct : RotorOracleCorrect σ₀ hb i R o → R.rotorLookup o x = rotorOf ((W σ₀ T_i).symbols x)`, and at the next stages with the SAME T_i oracle outside M: `rotorLookup1_correct` (T_{i+1}), `rotorLookup2_correct` (T_{i+2}); `visitedLookup_correct : Realises S σ₀ i → VisOracleCorrect … → visitedLookup S o u = (W σ₀ T_i).visited u` (and `visitedLookup_correct_arcs` through the erasure);
* **extensionality** under equal stored data and equal relevant oracle answers: `rotorLookup_ext` (same record, oracles agreeing at x), `visitedLookup_ext`, and across returns `rotorLookup_ext_returns`; **stored cells need no oracle**: `rotorLookup_material_ext` (all three lookups on M agree for any two oracles), `visitedLookup_stored_ext`;
* **the no-flip facts**: `exchanged_subset_material` (F_i ⊆ cells(Γ_i) ⊆ M, F_{i+1} ⊆ cells(Γ_{i+1}) ⊆ M, F_{i+2} ⊆ cells(Γ_{i+2}) ⊆ cells(Γ_{i+1}) ∪ cells(Φ_i) ⊆ M — the last through the existing `gammaCells_succ_subset`), `offMaterial_untouchedDuring : ¬ R.Material x → UntouchedDuring (lapIter i σ₀) 3 x`, `rotor_offMaterial` (the T_i rotor of a cell off M is its rotor at T_{i+1}, T_{i+2} and T_{i+3}).

**Mathematical state-only functions, not executable code.** `tileFrom` chooses a registered corner with `Classical.choose`; every `if` on a proposition of the record uses classical decidability; the oracles are arbitrary functions on their restricted domains. Nothing here is a finite adaptive-query implementation, a query bound or a trace-termination claim.

## 6. Manuscript correspondence

| manuscript | Lean |
|---|---|
| arcs as (cell, corner); one arc fixes the tile (Step 2) | `StoredArc`, `cornerTile`, `arc_tile`, `arc_rotor` |
| S_i's G0, att (𝒯_i curves), G1, fos (𝒯_{i+1} curves) | `RealisesArcs.arcs0/arcsAtt/arcs1/arcsFos` |
| M_i = cells(Γ_i) ∪ cells(A_i) ∪ cells(Γ_{i+1}) ∪ cells(Φ_i) | `Material`, `material_iff`, `material_iff_cells` |
| (K1) by precedence; the 𝒯_{i+1}, 𝒯_{i+2} rotors by (T1) on F_i, F_{i+1} | `recoverTile`, `recoverTile_eq`, `recoverRotor1_eq`, `recoverRotor2_eq` |
| ρ_{i+2} = r_i ⊕ [F_i] ⊕ [F_{i+1}] (M7 §4) | `materialRotor2`, `rotorLookup2_correct` |
| Q_rot permitted only off M_i; no flip outside the material through lap i+2 | `rotorLookup`'s oracle type; `exchanged_subset_material`, `rotor_offMaterial` |
| Q_vis permitted only off dom(N_i) | `visitedLookup`'s oracle type |

## 7. Verification evidence (`docs/stored_arcs_evidence/`)

`EVIDENCE=docs/stored_arcs_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](stored_arcs_evidence/verify_parity_output.txt)): PASS — the root build, the Parity root (twenty modules), each module compiled with `lake env lean`, the statement probe ([theorem_statements.txt](stored_arcs_evidence/theorem_statements.txt), 530 named declarations), the kernel dependency audit over 889 constants with dependencies only within {propext, Classical.choice, Quot.sound} ([kernel_axiom_audit.txt](stored_arcs_evidence/kernel_axiom_audit.txt)), no placeholder token in the 22 Lean sources, and `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `scripts/verify.sh` was run on a scratch copy of the tree (it regenerates the two root statement files): PASS ([existing_verify_sh_output.txt](stored_arcs_evidence/existing_verify_sh_output.txt)), and the regenerated `docs/theorem_statements.txt` and `docs/kernel_axiom_audit.txt` are byte-identical to the repository's. The seven earlier evidence archives are byte-identical to the baseline (`git diff --stat HEAD` over them is empty); the only changes to existing files are the comment edits of §1, the two new imports in `All.lean`, the regenerated `TheoremStatements.lean` and the verifier.

The verifier now also protects `docs/anchor_recovery_evidence`; the refusals were retested on a scratch replica with a build shim ([refusal_rehearsal_log.txt](stored_arcs_evidence/refusal_rehearsal_log.txt)): the new archive plain, with a trailing slash, as a dot path, as an absolute path, through a symlink alias, a descendant through the symlink, an archive descendant, three earlier archives, an existing non-archive directory, an existing file, a path outside docs/ and docs/ itself — fifteen refusals with status 2, no build invoked, the replica unchanged.

## 8. Remaining gaps and the bridge to finite anchor tracing

* **Not claimed**: that the observable record (half-edge membership) alone determines the tiles; the faithful geometry is proved from the refined record, whose erasure it is. No executable finite-query implementation, query bound or trace termination is claimed: the lookups are total mathematical functions of the record and an oracle, with classical decisions.
* **The bridge to finite anchor tracing** (deferred): a trace of the T_i curve through a decision cell's other arc would step from arc to arc using `rotorLookup` (K1 on the material, the oracle off it), testing at each cell entered the anchor rules of `Anchors.lean` with `anchorValue` and the visitedness by `visitedLookup`; what remains is the traversal itself (the frozen step from one arc to the next, the finiteness of the curve from `FiniteOrigin`-type results, the stop at the first anchor or on closing), the curve cache, the residual-bit scheduling, and the (D)/(E) anchors. Nothing about these is formalised, and no parity elimination, closure or necessity on R is inferred.
* The principal history claims are for actual block-aligned returns; the corner and erasure lemmas and the tile/rotor determination hold for any tiling.
