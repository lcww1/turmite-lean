# Phase III D5b.1 — Canonical local incidence and universal flanking

D5b.1 implements approved D5a claims N1–N3 on the unchanged full-F interval carrier. The actual old visit–arc bijection, complementary local-arc involution, independent old incidence and universal final flanking equations are kernel proved. Only the existing extraction termination condition is used for interval statements. Arc-only statements do not require termination. This report and its evidence cover D5b.1 only.

## 1. Sources and conventions

New modules are [LocalIncidence.lean](../TurmiteLean/Phase3/LocalIncidence.lean), [LocalIncidenceExamples.lean](../TurmiteLean/Phase3/LocalIncidenceExamples.lean) and [All.lean](../TurmiteLean/Phase3/All.lean). The aggregate imports only the two completed D5b.1 modules. The approved [D5a specification](phase3_D5a_mathematical_specification.md), §§3–4 and N1–N3, and [D5a implementation plan](phase3_D5a_implementation_plan.md) remain unchanged.

Fix arbitrary `T : Configuration`, finite duplicate-free `F : ExchangedCells` and, for intervals, `h : SegmentExtraction.Terminates T F`. Let `I = Phase2.Interval T F h`, `E = Phase2.EntryPort F`, `X = Phase2.ExitPort F`. The archived geometric colouring supplies entry ends and exit starts; it is not a chosen orientation of a curve. The interval carrier remains `S.Edge` for the old geometrically extracted segment matching. Final routing means the full `F.switchConfiguration T`.

The entry-end convention is `e = intervalEnd`, exit-start convention `s = intervalStart`, and canonical entry inverse `j = intervalOfEntry`. Forward current routing is `π_U = currentSuccessor T F h U`, with formula `S.edge(R_U(e(J)))`. The implementation retains the archived direction `S ∘ R_U` on entry labels and inverse full-port product on exit-start labels. Neither the old arc quotient nor the segment quotient is replaced by cell-coordinate equality.

## 2. Actual old arcs and the canonical bijection

The new definitions are exactly:

```lean
abbrev OldVisit (F : ExchangedCells) := Phase2.EntryPort F
abbrev OldArcInF (T : Configuration) (F : ExchangedCells) :=
  {a : T.Arc // F.Contains (T.arcCell a)}
```

`oldVisitArc T F v` is the actual internal old arc `T.arc (F.global v.val)` together with its F-membership proof. `T.Arc` is the archived internal-matching edge quotient. It is not a curve component, interval edge or cell identifier.

For a lattice half-edge r, `normalizeOld T r` is r if r is an entry, and `T.internal r` otherwise. The physical internal entry/exit flip proves that the result is an entry. Internal involutivity proves that normalization is invariant under the old internal matching, while the cell is unchanged. Thus `oldArcEntry` is a well-defined quotient lift on actual old arcs. `oldArcVisit` returns the F-port at this canonical entry. No arbitrary representative or component orientation is selected.

`old_visit_arc_injective` explicitly applies the archived `Configuration.arc_eq_iff`. Its equal-half-edge alternative gives equal visits; its internal-partner alternative contradicts the entry/exit flip because both visits are entries. `old_visit_arc_left_inv` and `old_visit_arc_right_inv` prove the two inverse identities. `oldVisitArcBijection T F : Bijection (OldVisit F) (OldArcInF T F)` packages these maps.

`otherOldArc` transports `Phase2.oppositeEntry F` through this bijection. The implementation proves:

```text
otherOldArc(otherOldArc(a)) = a
otherOldArc(a) ≠ a
T.arcCell(otherOldArc(a)) = T.arcCell(a)
```

`old_arcs_at_visit` proves exhaustiveness: an old F-arc at the visit's cell is exactly its arc or the opposite entry's arc. `exactly_two_old_arcs` supplies two distinct actual arcs at each `x : F.CellIn`, proves both cell equalities and this exhaustive classification. The statement is vacuous when F is empty. `no_old_visit_of_empty` and `no_old_arc_of_empty` prove the empty case without a nonemptiness or global finite-configuration hypothesis.

These definitions and results depend only on T,F. They do not depend on final routing, interval lengths, companions or dynamics. The other-local-arc involution does not assert an involution on old curve components: two different local arcs can belong to the same curve.

## 3. Independent incidence and the physical theorem

All following definitions expose T,F,h in their elaborated types:

```text
incomingOld(v)  = j(v)
outgoingOld(v)  = s⁻¹((currentPairingBijection T F).toFun(v))
oldStartVisit(J)= (currentPairingBijection T F).invFun(s(J))
oldEndVisit(J)  = e(J)
leftOldFlank(J) = incomingOld(oppositeEntry F (oldStartVisit(J)))
rightOldFlank(J)= outgoingOld(oppositeEntry F (oldEndVisit(J)))
```

Here the pairing bijection is the old physical `R_T`, and s⁻¹ is the inverse of the archived exit-start bijection. `outgoingOld`, `leftOldFlank` and `rightOldFlank` contain no final successor or predecessor. The archived entry/exit bijections prove the endpoint and inverse incidence identities.

`old_visit_flanks` proves `π_T(incomingOld(v)) = outgoingOld(v)` from the archived successor formula and the independently specified old exit. `old_incoming_outgoing_orbit` uses native common-forward iterates with witnesses `(1,0)`; `old_incoming_outgoing_owner` then derives equality of old native quotient classes. No connectivity or ownership assertion is built into a definition.

`final_visit_routing` proves the complementary tile identity

```text
π_final(incomingOld(v)) = outgoingOld(oppositeEntry F v).
```

Its physical inputs are the archived `current_successor_formula`, `final_local_matching` and `repairing_other_old_exit`. The last result is the actual complementary Truchet tile table: the new exit from an entry is the old exit of the other entry at that cell. It is not an abstract supplied repairing matching. Combining that identity with opposite-entry involutivity and the independent incidence inverse laws proves:

```text
final_flanking_predecessor: π_final(leftOldFlank(J)) = J
final_flanking_successor:   π_final(J) = rightOldFlank(J)
final_flanking:             both identities together
```

The only hypotheses are T,F,h and `J : Interval T F h`. There is no extra outside-agreement premise, because the final configuration is defined to be the full F-switch. No marked curve, STAR, planar embedding, box or LLRR condition is used. Empty F is included by its empty interval carrier; fixed labels and coinciding L,J,R are allowed.

## 4. Physical controls

All controls are Lean theorems, using archived concrete configurations and extraction certificates. Finite tile/side tables are checked by ordinary kernel-accepted `decide`; noncomputable extracted interval values are proved using archived first-return and matching certificates. There is no fabricated abstract S. [Physical control evidence](phase3_D5b1_evidence/final/physical_example_results.json) records the exact audited types.

| Control | Independently checked content |
|---|---|
| Empty F | `empty_no_objects`: no visits, actual old F-arcs or extracted intervals, hence no flank instantiation. |
| One-cell blank join | Two distinct actual arcs at `(0,0)`; old N→E and S→W; out(vᵢ)=Iᵢ; L(Iᵢ)=R(Iᵢ)=I₁₋ᵢ; final successor swaps the two labels. The archived old table fixes both, so this is the actual join. |
| One-cell shared-old split | Old N→W and S→E; out(vᵢ)=I₁₋ᵢ; L(Iᵢ)=R(Iᵢ)=Iᵢ; final successor fixes both labels. The archived old table swaps them, so this is the actual split into parallel S/R fixed intervals. |
| Adjacent zero-length segment | The archived zero-step FirstReturn certificate is retained. I₃ has entry end `(1,0,W)` and exit start `(0,0,E)`, distinct ports. Independently computed L(I₃)=I₁, R(I₃)=I₂, π_final(I₁)=I₃ and π_final(I₃)=I₂ verify both flank identities. |
| Shared cell, distinct arcs | `singleton_actual_arcs` and `shared_fixed_flanks_and_arcs` prove actual arc inequality together with equal cell coordinates. Fixed interval flanks do not collapse these arcs. |

The adjacent example uses all four preserved entry labels `0=(0,0,N)`, `1=(0,0,S)`, `2=(1,0,E)`, `3=(1,0,W)`. Independent old exit/start values give the complete tables:

| i | opposite entry | old successor / outgoing label | L(Iᵢ) | R(Iᵢ) = final successor |
|---|---|---|---|---|
| 0 | 1 | 3 | 2 | 1 |
| 1 | 0 | 1 | 0 | 3 |
| 2 | 3 | 2 | 3 | 0 |
| 3 | 2 | 0 | 1 | 2 |

The example proofs of outgoing labels compare physical old exits with extracted interval start ports. Their L/R tables follow from those endpoints and the opposite-entry table, rather than applying the final flanking theorem to its own definitions. The final successor tables are separately frozen, kernel-verified inputs. No substantial new geometric certificate was needed.

## 5. Verification and preservation

The new entry point is [scripts/verify_phase3.sh](../scripts/verify_phase3.sh), backed by [scripts/phase3/verify_D5b1.py](../scripts/phase3/verify_D5b1.py) and [scripts/phase3/KernelAudit.lean](../scripts/phase3/KernelAudit.lean). Run:

```sh
sh scripts/verify_phase3.sh
# Optional isolated rerun, still wholly inside this project:
sh scripts/verify_phase3.sh --out .lake/phase3_D5b1/review_audit
```

The preservation manifest records all 871 committed hashes plus both approved D5a hashes. The verifier checks every frozen hash after each command, branch/HEAD, both annotated tag objects and targets, the unchanged Git index and empty tracked/staged diffs. It also compares all committed blobs directly before and after verification. The six consulted protected-reference hashes are checked read-only; no operation writes to either protected tree.

The audit compiles every nested D5b.1 module and the aggregate, runs the root `lake build`, enumerates named declarations with source lines, captures their exact types and every generated constant's type, and recursively scans proof sources and generated probes. Its combined import includes all Phase II declarations. The kernel audit rejects any project constant declared without a proof and collects transitive dependencies for every project constant; the parser accepts only `propext`, `Classical.choice`, `Quot.sound`.

Every frozen Phase II named type, all 562 additional Phase II constant types, all 738 A–C2 signatures and all 2,114 frozen dependency records are compared individually in the extended environment. An additional complete archived audit runs separately through the existing read-only `audit_archive.py`, with fresh outputs in this evidence area. The historical writer wrappers are never invoked. The Lake manifest still contains no external packages.

The final audit result and counts are recorded in [verification_summary.json](phase3_D5b1_evidence/final/verification_summary.json). Canonical exact inventories are [Phase3StatementChecks.txt](phase3_D5b1_evidence/final/Phase3StatementChecks.txt), [Phase3AllConstantChecks.txt](phase3_D5b1_evidence/final/Phase3AllConstantChecks.txt) and [phase3_kernel_audit.txt](phase3_D5b1_evidence/final/phase3_kernel_audit.txt). Generated proof/normalization auxiliaries are listed separately. Canonical inventories are reproducible; timing and build-cache logs describe the particular run.

Final result: **PASS**. All 14 top-level audit commands and the nested archived audit's 59 commands exited 0. The Phase III aggregate builds successfully (43 jobs); the root archived target builds successfully (35 jobs). Individual compiles and the final build logs have no warnings or errors.

| Audited item | Result |
|---|---|
| New named declarations | 72: 55 theorems and 17 definitions/abbreviations |
| New constant types and dependency records | 78, covering all 72 named declarations and 6 generated auxiliaries |
| Combined project dependency records | 2,192 = 2,114 frozen + 78 new |
| Physical control groups | 5, all `KERNEL_PASS` |
| Frozen Phase II declarations | All 466 types preserved individually; 341 are theorems |
| Frozen Phase II additional constant types | All 562 preserved individually |
| Frozen combined dependency records | All 2,114 preserved individually |
| A–C2 | All 738 signature outputs and 1,552 records reproduced byte-identically by the separate archived audit |
| Committed files | All 871 hash-identical and blob-identical to v2 HEAD |
| Approved D5a documents | Both hash-identical; preserved hashes in the manifest |
| Consulted protected references | Six recorded hashes unchanged; references were accessed read-only |
| Proof scan and kernel assumptions | PASS; only `propext`, `Classical.choice`, `Quot.sound`; no external packages |

All 72 source names, declaration kinds and line locations are recorded in [phase3_declarations.json](phase3_D5b1_evidence/final/phase3_declarations.json). [Phase3AllConstantChecks.txt](phase3_D5b1_evidence/final/Phase3AllConstantChecks.txt) includes exact definition types as well as theorems. The six generated constants are normalization's equation lemma and quotient/subtype/finite-label proof auxiliaries; all are audited, including ones with no dependency on the trusted foundations.

The annotated tag objects and targets remain:

| Tag | Annotated object | Commit target |
|---|---|---|
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |

The unchanged index SHA-256 is `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4`. Source hashes, command output hashes and the audit script hash are captured in the summary and [output_hashes.json](phase3_D5b1_evidence/final/output_hashes.json); [preservation_results.json](phase3_D5b1_evidence/final/preservation_results.json) records the successful final preservation comparison. Historical records, including the approved Phase II release-report newline exception, remain unchanged.

## 6. Specification correspondence and review boundary

No mathematical correction or stronger hypothesis was required relative to D5a N1–N3. The unique-entry quotient lift makes the previously specified canonical old-arc inverse explicit. Helpers `normalizeOld`, `oldArcEntry`, `oldArcVisit`, endpoint lemmas and finite label tables expose this construction; they add no assumed conclusion. Compiler unfolding fixes in the new example proofs do not change the mathematical conventions.

The actual results here are local arcs and old/final interval routing. D5a's later routing-hypergraph, interaction-block, marked companion and box claims remain paper proposals. D5a's new computed controls C1–C3 for those later stages are not claimed as new kernel theorems in D5b.1. Existing finite controls reused here remain actual kernel proofs.

D5b.2 requires a new authorisation: independently define physical routing incidence/darts and finite-walk connectivity, then prove its equivalence with the existing native current orbit relation before any component bijection. That definition and proof have not begun. Interaction blocks, Γ/STAR attachments, boxes and LLRR dynamics are also outside this deliverable.

No staging, commit, tag, merge, rebase or push is performed. HEAD remains `e6121550c13ce1729e5210407831416f4d57f4ba` on `phase3-D5-attachments-spec`; both archival tags remain unchanged. The expected non-ignored additions are the three Phase III modules, separate audit infrastructure, fresh D5b.1 report/evidence and the two pre-existing approved D5a documents. Tracked and staged diffs remain empty.

## 7. Complete new theorem inventory

The following appendix is generated from kernel-printed `#check @` output. It exposes all quantified hypotheses, including section parameters, for every new theorem; types are copied unchanged from the audit inventory. Fully qualified names distinguish imported carriers and concrete configurations. Any displayed `⋯` abbreviates a proof term in Lean's printer, not a missing proof or hypothesis. The checked probe and source files are retained alongside it.

### `normalize_old_entry`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:18](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.normalize_old_entry : ∀ (T : TurmiteLean.Configuration) (r : TurmiteLean.LatticeHalfEdge),
  TurmiteLean.TruchetOrientation.isEntry (TurmiteLean.Phase3.normalizeOld T r) = true
```

### `normalize_old_internal`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:23](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.normalize_old_internal : ∀ (T : TurmiteLean.Configuration) (r : TurmiteLean.LatticeHalfEdge),
  TurmiteLean.Phase3.normalizeOld T (T.internal r) = TurmiteLean.Phase3.normalizeOld T r
```

### `normalize_old_cell`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:28](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.normalize_old_cell : ∀ (T : TurmiteLean.Configuration) (r : TurmiteLean.LatticeHalfEdge),
  (TurmiteLean.Phase3.normalizeOld T r).cell = r.cell
```

### `old_arc_entry_flag`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:42](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_arc_entry_flag : ∀ (T : TurmiteLean.Configuration) (a : T.Arc),
  TurmiteLean.TruchetOrientation.isEntry (TurmiteLean.Phase3.oldArcEntry T a) = true
```

### `old_arc_entry_cell`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:47](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_arc_entry_cell : ∀ (T : TurmiteLean.Configuration) (a : T.Arc),
  (TurmiteLean.Phase3.oldArcEntry T a).cell = T.arcCell a
```

### `old_arc_entry_at_entry`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:52](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_arc_entry_at_entry : ∀ (T : TurmiteLean.Configuration) (r : TurmiteLean.LatticeHalfEdge),
  TurmiteLean.TruchetOrientation.isEntry r = true → TurmiteLean.Phase3.oldArcEntry T (T.arc r) = r
```

### `old_arc_entry_realizes`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:57](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_arc_entry_realizes : ∀ (T : TurmiteLean.Configuration) (a : T.Arc),
  T.arc (TurmiteLean.Phase3.oldArcEntry T a) = a
```

### `old_visit_arc_cell`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:70](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_visit_arc_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (v : TurmiteLean.Phase3.OldVisit F), T.arcCell (TurmiteLean.Phase3.oldVisitArc T F v).val = v.val.cell.val
```

### `old_arc_visit_global`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:80](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_arc_visit_global : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.OldArcInF T F),
  F.global (TurmiteLean.Phase3.oldArcVisit T F a).val = TurmiteLean.Phase3.oldArcEntry T a.val
```

### `old_arc_visit_cell`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:83](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_arc_visit_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.OldArcInF T F), (TurmiteLean.Phase3.oldArcVisit T F a).val.cell.val = T.arcCell a.val
```

### `old_visit_arc_injective`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:87](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_visit_arc_injective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  {v w : TurmiteLean.Phase3.OldVisit F},
  TurmiteLean.Phase3.oldVisitArc T F v = TurmiteLean.Phase3.oldVisitArc T F w → v = w
```

### `old_visit_arc_left_inv`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:98](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_visit_arc_left_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (v : TurmiteLean.Phase3.OldVisit F), TurmiteLean.Phase3.oldArcVisit T F (TurmiteLean.Phase3.oldVisitArc T F v) = v
```

### `old_visit_arc_right_inv`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:105](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_visit_arc_right_inv : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.OldArcInF T F), TurmiteLean.Phase3.oldVisitArc T F (TurmiteLean.Phase3.oldArcVisit T F a) = a
```

### `opposite_old_visit_involutive`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:119](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.opposite_old_visit_involutive : ∀ (F : TurmiteLean.ExchangedCells)
  (v : TurmiteLean.Phase3.OldVisit F), TurmiteLean.Phase2.oppositeEntry F (TurmiteLean.Phase2.oppositeEntry F v) = v
```

### `other_old_arc_at_visit`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:129](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.other_old_arc_at_visit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase3.otherOldArc T F (TurmiteLean.Phase3.oldVisitArc T F v) =
    TurmiteLean.Phase3.oldVisitArc T F (TurmiteLean.Phase2.oppositeEntry F v)
```

### `other_old_arc_involutive`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:135](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.other_old_arc_involutive : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.OldArcInF T F), TurmiteLean.Phase3.otherOldArc T F (TurmiteLean.Phase3.otherOldArc T F a) = a
```

### `other_old_arc_distinct`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:140](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.other_old_arc_distinct : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.OldArcInF T F), TurmiteLean.Phase3.otherOldArc T F a ≠ a
```

### `other_old_arc_same_cell`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:148](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.other_old_arc_same_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (a : TurmiteLean.Phase3.OldArcInF T F), T.arcCell (TurmiteLean.Phase3.otherOldArc T F a).val = T.arcCell a.val
```

### `old_arcs_at_visit`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:155](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_arcs_at_visit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (v : TurmiteLean.Phase3.OldVisit F) (a : TurmiteLean.Phase3.OldArcInF T F),
  T.arcCell a.val = v.val.cell.val ↔
    a = TurmiteLean.Phase3.oldVisitArc T F v ∨
      a = TurmiteLean.Phase3.oldVisitArc T F (TurmiteLean.Phase2.oppositeEntry F v)
```

### `exactly_two_old_arcs`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:170](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.exactly_two_old_arcs : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (x : F.CellIn),
  ∃ a b,
    a ≠ b ∧
      T.arcCell a.val = x.val ∧
        T.arcCell b.val = x.val ∧ ∀ (c : TurmiteLean.Phase3.OldArcInF T F), T.arcCell c.val = x.val ↔ c = a ∨ c = b
```

### `no_old_visit_of_empty`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:182](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.no_old_visit_of_empty : ∀ (F : TurmiteLean.ExchangedCells),
  F.cells = [] → ∀ (v : TurmiteLean.Phase3.OldVisit F), False
```

### `no_old_arc_of_empty`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:186](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.no_old_arc_of_empty : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells),
  F.cells = [] → ∀ (a : TurmiteLean.Phase3.OldArcInF T F), False
```

### `incoming_old_end`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:210](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.incoming_old_end : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase2.intervalEnd T F h (TurmiteLean.Phase3.incomingOld T F h v) = v
```

### `outgoing_old_start`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:213](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.outgoing_old_start : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase2.intervalStart T F h (TurmiteLean.Phase3.outgoingOld T F h v) =
    (TurmiteLean.Phase2.currentPairingBijection T F).toFun v
```

### `outgoing_old_edge`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:217](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.outgoing_old_edge : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  (TurmiteLean.SegmentExtraction.matching T F h).edge ((TurmiteLean.SequentialRepairing.localMatching T F).mate v.val) =
    TurmiteLean.Phase3.outgoingOld T F h v
```

### `outgoing_old_start_visit`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:223](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.outgoing_old_start_visit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase3.oldStartVisit T F h (TurmiteLean.Phase3.outgoingOld T F h v) = v
```

### `outgoing_old_of_start`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:229](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.outgoing_old_of_start : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.outgoingOld T F h (TurmiteLean.Phase3.oldStartVisit T F h J) = J
```

### `incoming_old_of_end`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:235](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.incoming_old_of_end : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.incomingOld T F h (TurmiteLean.Phase3.oldEndVisit T F h J) = J
```

### `old_visit_flanks`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:238](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_visit_flanks : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase2.currentSuccessor T F h T (TurmiteLean.Phase3.incomingOld T F h v) =
    TurmiteLean.Phase3.outgoingOld T F h v
```

### `old_incoming_outgoing_orbit`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:243](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_incoming_outgoing_orbit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h T (TurmiteLean.Phase3.incomingOld T F h v)
    (TurmiteLean.Phase3.outgoingOld T F h v)
```

### `old_incoming_outgoing_owner`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:248](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.old_incoming_outgoing_owner : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h T (TurmiteLean.Phase3.incomingOld T F h v) =
    TurmiteLean.Phase2.currentIntervalOrbitClass T F h T (TurmiteLean.Phase3.outgoingOld T F h v)
```

### `final_visit_routing`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:254](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.final_visit_routing : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) (TurmiteLean.Phase3.incomingOld T F h v) =
    TurmiteLean.Phase3.outgoingOld T F h (TurmiteLean.Phase2.oppositeEntry F v)
```

### `final_flanking_predecessor`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:260](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.final_flanking_predecessor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) (TurmiteLean.Phase3.leftOldFlank T F h J) = J
```

### `final_flanking_successor`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:265](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.final_flanking_successor : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) J = TurmiteLean.Phase3.rightOldFlank T F h J
```

### `final_flanking`

Source: [TurmiteLean/Phase3/LocalIncidence.lean:273](../TurmiteLean/Phase3/LocalIncidence.lean).

```lean
TurmiteLean.Phase3.final_flanking : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) (TurmiteLean.Phase3.leftOldFlank T F h J) = J ∧
    TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) J = TurmiteLean.Phase3.rightOldFlank T F h J
```

### `LocalIncidenceExamples.empty_no_objects`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:8](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.empty_no_objects : ∀ (T : TurmiteLean.Configuration),
  (∀ (_v : TurmiteLean.Phase3.OldVisit TurmiteLean.GeometricExamples.empty), False) ∧
    (∀ (_a : TurmiteLean.Phase3.OldArcInF T TurmiteLean.GeometricExamples.empty), False) ∧
      ∀ (_J : TurmiteLean.Phase2.Interval T TurmiteLean.GeometricExamples.empty ⋯), False
```

### `LocalIncidenceExamples.single_visit_distinct`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:14](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.single_visit_distinct : TurmiteLean.Phase2.SwitchExamples.singleEntry 0 ≠
  TurmiteLean.Phase2.SwitchExamples.singleEntry 1
```

### `LocalIncidenceExamples.singleton_actual_arcs`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:16](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_actual_arcs : ∀ (T : TurmiteLean.Configuration),
  (TurmiteLean.Phase3.oldVisitArc T TurmiteLean.GeometricExamples.single
          (TurmiteLean.Phase2.SwitchExamples.singleEntry 0)).val ≠
      (TurmiteLean.Phase3.oldVisitArc T TurmiteLean.GeometricExamples.single
          (TurmiteLean.Phase2.SwitchExamples.singleEntry 1)).val ∧
    T.arcCell
        (TurmiteLean.Phase3.oldVisitArc T TurmiteLean.GeometricExamples.single
            (TurmiteLean.Phase2.SwitchExamples.singleEntry 0)).val =
      T.arcCell
        (TurmiteLean.Phase3.oldVisitArc T TurmiteLean.GeometricExamples.single
            (TurmiteLean.Phase2.SwitchExamples.singleEntry 1)).val
```

### `LocalIncidenceExamples.singleton_physical_old_pairs`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:26](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_physical_old_pairs : TurmiteLean.GeometricExamples.blank.internal
      { cell := (0, 0), side := TurmiteLean.Side.north } =
    { cell := (0, 0), side := TurmiteLean.Side.east } ∧
  TurmiteLean.GeometricExamples.blank.internal { cell := (0, 0), side := TurmiteLean.Side.south } =
      { cell := (0, 0), side := TurmiteLean.Side.west } ∧
    TurmiteLean.GeometricExamples.sharedOld.internal { cell := (0, 0), side := TurmiteLean.Side.north } =
        { cell := (0, 0), side := TurmiteLean.Side.west } ∧
      TurmiteLean.GeometricExamples.sharedOld.internal { cell := (0, 0), side := TurmiteLean.Side.south } =
        { cell := (0, 0), side := TurmiteLean.Side.east }
```

### `LocalIncidenceExamples.singleton_opposite_table`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:32](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_opposite_table : ∀ (i : Fin 2),
  TurmiteLean.Phase2.oppositeEntry TurmiteLean.GeometricExamples.single
      (TurmiteLean.Phase2.SwitchExamples.singleEntry i) =
    TurmiteLean.Phase2.SwitchExamples.singleEntry (TurmiteLean.Phase2.SwitchExamples.singleSwap i)
```

### `LocalIncidenceExamples.single_swap_twice`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:37](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.single_swap_twice : ∀ (i : Fin 2),
  TurmiteLean.Phase2.SwitchExamples.singleSwap (TurmiteLean.Phase2.SwitchExamples.singleSwap i) = i
```

### `LocalIncidenceExamples.singleton_start_port`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:41](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_start_port : ∀ (T : TurmiteLean.Configuration)
  (h : TurmiteLean.SegmentExtraction.Terminates T TurmiteLean.GeometricExamples.single),
  (∀ (p : TurmiteLean.GeometricExamples.single.Port),
      (TurmiteLean.SegmentExtraction.matching T TurmiteLean.GeometricExamples.single h).mate p =
        TurmiteLean.GeometricExamples.singleBlankEndpoint p.side) →
    ∀ (i : Fin 2),
      (TurmiteLean.Phase2.intervalStart T TurmiteLean.GeometricExamples.single h
            (TurmiteLean.Phase2.SwitchExamples.singleInterval T h i)).val =
        TurmiteLean.GeometricExamples.singleBlankEndpoint (TurmiteLean.Phase2.SwitchExamples.singleEntry i).val.side
```

### `LocalIncidenceExamples.singleton_blank_outgoing`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:47](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_blank_outgoing : ∀ (i : Fin 2),
  TurmiteLean.Phase3.outgoingOld TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.Phase2.SwitchExamples.singleEntry i) =
    TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i
```

### `LocalIncidenceExamples.singleton_shared_outgoing`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:58](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_shared_outgoing : ∀ (i : Fin 2),
  TurmiteLean.Phase3.outgoingOld TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates (TurmiteLean.Phase2.SwitchExamples.singleEntry i) =
    TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
      TurmiteLean.GeometricExamples.shared_terminates (TurmiteLean.Phase2.SwitchExamples.singleSwap i)
```

### `LocalIncidenceExamples.singleton_blank_start_visit`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:69](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_blank_start_visit : ∀ (i : Fin 2),
  TurmiteLean.Phase3.oldStartVisit TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
      (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) =
    TurmiteLean.Phase2.SwitchExamples.singleEntry i
```

### `LocalIncidenceExamples.singleton_shared_start_visit`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:79](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_shared_start_visit : ∀ (i : Fin 2),
  TurmiteLean.Phase3.oldStartVisit TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
      TurmiteLean.GeometricExamples.shared_terminates
      (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.shared_terminates i) =
    TurmiteLean.Phase2.SwitchExamples.singleEntry (TurmiteLean.Phase2.SwitchExamples.singleSwap i)
```

### `LocalIncidenceExamples.singleton_blank_flanks`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:89](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_blank_flanks : ∀ (i : Fin 2),
  TurmiteLean.Phase3.leftOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) =
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleSwap i) ∧
    TurmiteLean.Phase3.rightOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) =
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleSwap i)
```

### `LocalIncidenceExamples.singleton_shared_flanks`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:102](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_shared_flanks : ∀ (i : Fin 2),
  TurmiteLean.Phase3.leftOldFlank TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates i) =
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.shared_terminates i ∧
    TurmiteLean.Phase3.rightOldFlank TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates i) =
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.shared_terminates i
```

### `LocalIncidenceExamples.singleton_final_tables`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:116](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.singleton_final_tables : ∀ (i : Fin 2),
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯
        (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.blank)
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯ i) =
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.blank ⋯
        (TurmiteLean.Phase2.SwitchExamples.singleSwap i) ∧
    TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
        TurmiteLean.GeometricExamples.shared_terminates
        (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld)
        (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates i) =
      TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
        TurmiteLean.GeometricExamples.shared_terminates i
```

### `LocalIncidenceExamples.adjacent_opposite_table`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:132](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.adjacent_opposite_table : ∀ (i : Fin 4),
  TurmiteLean.Phase2.oppositeEntry TurmiteLean.GeometricExamples.adjacent
      (TurmiteLean.Phase2.SwitchExamples.adjEntry i) =
    TurmiteLean.Phase2.SwitchExamples.adjEntry (TurmiteLean.Phase3.LocalIncidenceExamples.adjacentOpposite i)
```

### `LocalIncidenceExamples.adjacent_outgoing_table`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:137](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.adjacent_outgoing_table : ∀ (i : Fin 4),
  TurmiteLean.Phase3.outgoingOld TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      (TurmiteLean.Phase2.SwitchExamples.adjEntry i) =
    TurmiteLean.Phase2.SwitchExamples.adjInterval (TurmiteLean.Phase2.SwitchExamples.piNone i)
```

### `LocalIncidenceExamples.adjacent_old_start_table`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:147](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.adjacent_old_start_table : ∀ (i : Fin 4),
  TurmiteLean.Phase3.oldStartVisit TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      (TurmiteLean.Phase2.SwitchExamples.adjInterval i) =
    TurmiteLean.Phase2.SwitchExamples.adjEntry (TurmiteLean.Phase2.SwitchExamples.piNone i)
```

### `LocalIncidenceExamples.adjacent_flank_tables`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:156](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.adjacent_flank_tables : ∀ (i : Fin 4),
  TurmiteLean.Phase3.leftOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.Phase2.SwitchExamples.adjInterval i) =
      TurmiteLean.Phase2.SwitchExamples.adjInterval (TurmiteLean.Phase3.LocalIncidenceExamples.adjacentLeft i) ∧
    TurmiteLean.Phase3.rightOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.Phase2.SwitchExamples.adjInterval i) =
      TurmiteLean.Phase2.SwitchExamples.adjInterval (TurmiteLean.Phase3.LocalIncidenceExamples.adjacentRight i)
```

### `LocalIncidenceExamples.adjacent_empty_flanks`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:172](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.adjacent_empty_flanks : TurmiteLean.SegmentExtraction.FirstReturn
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
    (TurmiteLean.Phase2.SwitchExamples.adjEntry 3).val TurmiteLean.GeometricExamples.adjacentEast 0 ∧
  (TurmiteLean.Phase3.oldEndVisit TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
          (TurmiteLean.Phase2.SwitchExamples.adjInterval 3)).val =
      TurmiteLean.GeometricExamples.adjacentWest ∧
    (TurmiteLean.Phase2.intervalStart TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
            (TurmiteLean.Phase2.SwitchExamples.adjInterval 3)).val =
        TurmiteLean.GeometricExamples.adjacentEast ∧
      TurmiteLean.Phase3.leftOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
            (TurmiteLean.Phase2.SwitchExamples.adjInterval 3) =
          TurmiteLean.Phase2.SwitchExamples.adjInterval 1 ∧
        TurmiteLean.Phase3.rightOldFlank TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
              (TurmiteLean.Phase2.SwitchExamples.adjInterval 3) =
            TurmiteLean.Phase2.SwitchExamples.adjInterval 2 ∧
          TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
                ⋯ (TurmiteLean.GeometricExamples.adjacent.switchConfiguration TurmiteLean.GeometricExamples.blank)
                (TurmiteLean.Phase2.SwitchExamples.adjInterval 1) =
              TurmiteLean.Phase2.SwitchExamples.adjInterval 3 ∧
            TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank
                TurmiteLean.GeometricExamples.adjacent ⋯
                (TurmiteLean.GeometricExamples.adjacent.switchConfiguration TurmiteLean.GeometricExamples.blank)
                (TurmiteLean.Phase2.SwitchExamples.adjInterval 3) =
              TurmiteLean.Phase2.SwitchExamples.adjInterval 2
```

### `LocalIncidenceExamples.shared_fixed_flanks_and_arcs`

Source: [TurmiteLean/Phase3/LocalIncidenceExamples.lean:185](../TurmiteLean/Phase3/LocalIncidenceExamples.lean).

```lean
TurmiteLean.Phase3.LocalIncidenceExamples.shared_fixed_flanks_and_arcs : (∀ (i : Fin 2),
    TurmiteLean.Phase3.leftOldFlank TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
          TurmiteLean.GeometricExamples.shared_terminates
          (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.shared_terminates i) =
        TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates i ∧
      TurmiteLean.Phase3.rightOldFlank TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
          TurmiteLean.GeometricExamples.shared_terminates
          (TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
            TurmiteLean.GeometricExamples.shared_terminates i) =
        TurmiteLean.Phase2.SwitchExamples.singleInterval TurmiteLean.GeometricExamples.sharedOld
          TurmiteLean.GeometricExamples.shared_terminates i) ∧
  (TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
          (TurmiteLean.Phase2.SwitchExamples.singleEntry 0)).val ≠
      (TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
          (TurmiteLean.Phase2.SwitchExamples.singleEntry 1)).val ∧
    TurmiteLean.GeometricExamples.sharedOld.arcCell
        (TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
            (TurmiteLean.Phase2.SwitchExamples.singleEntry 0)).val =
      TurmiteLean.GeometricExamples.sharedOld.arcCell
        (TurmiteLean.Phase3.oldVisitArc TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single
            (TurmiteLean.Phase2.SwitchExamples.singleEntry 1)).val
```
