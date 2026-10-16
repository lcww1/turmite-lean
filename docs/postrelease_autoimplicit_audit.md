# Post-release auto-implicit audit — M0/M1

Date: 2026-10-16. Immutable release: `dbeaf12ec4b9ea21edd35af4c630466b9eb60022`. This is a structural signature/elaboration audit, not a source repair. It confirms one unintended concrete STAR proof parameter and no second instance under the checks below.

## Coverage and independent checks

| Population/check | Coverage |
| --- | --- |
| Archived named Phase III declarations | 1,169 / 1,169 located in the fresh environment |
| Archived named Phase III theorem statements | 801 / 801 reflected and associated with their source headers |
| Archived prefix-named Phase III constants | 1,543 / 1,543; exact printed signatures match individually |
| Generated constants in that archived population | 374; binder types inspected with the named declarations |
| Additional module-owned private Phase III auxiliaries | 12; 8 theorems and 4 definitions, all inspected |
| Total Phase III constants inspected | 1,555 (1,169 named + 386 generated/private) |
| Phase III source files scanned | 29, including aggregate `All.lean` |
| Non-aggregate sources elaborated in isolated no-auto overlays | 28 / 28 |
| Loaded project constants examined for dependency/foundation checks | 3,741 |
| Archived combined kernel dependency records compared | 3,657 / 3,657, no differences |

The 12 private helpers sit under `_private.TurmiteLean.Phase3...` rather than the archived `TurmiteLean.Phase3.` prefix. They explain the broader count; they are not new release declarations created by this task. Across the full loaded project, 84 private constants supplement the original 3,657 prefix-named constants.

This was not a count-only scan. `InspectDeclarationsV2.lean` reads each compiled constant's type and opaque proof body, telescopes its outer binders, records names/explicitness/types, tests whether each binder type is a proposition, and distinguishes a proof parameter from a term parameter of type `Prop`. All 801 named theorem entries are present in `theorem_binder_review.json`, with source location, source statement, full kernel type, binder metadata and the corresponding source-elaboration result. Full raw data are in `declarations.json` at `.lake/postrelease_adjacent_box/20261016T115036Z/`.

Independent intent controls consist of (a) source-written binder headers and namespace variable declarations, checked by re-elaboration with unknown-name generalisation disabled; (b) review of every implicit proof-binder candidate against its generating source/family; and (c) a separately written expected concrete signature for the reported example, tested by supplying the independently proved STAR certificate. The target expectation is not generated from the defective kernel type. Frozen signature comparison is used for preservation only, not as an independent specification oracle.

Coverage limitation: this is complete structural coverage of the 801 statements for the reported unknown-name/auto-binding mechanism, not a new independent mathematical review and respecification of all 801 propositions. The pre-existing source context can itself contain an unintended but explicitly declared hypothesis. No claim is made that these controls settle such a different intent error. The expected concrete signature and its finite STAR certificate are independently examined in the defect report; full mathematical review of the entire library is outside M0/M1.

## Confirmed suspect inventory

| Declaration | Binder | Source/diagnostic | Classification |
| --- | --- | --- | --- |
| `TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box` | implicit `adjacent_star0 : Star blank adjacent (blank_terminates adjacent) (adjacentGamma 0)` | `GammaReturnBoxExamples.lean:37`; no-auto overlay rejects the identifier | Confirmed unintended proof parameter |

Its exact fully qualified type, independent positive STAR certificate, expected concrete signature and absence of downstream dependants are recorded in [the defect report](postrelease_adjacent_box_defect.md). `adjacent_box` is a real theorem; `adjacent_star0` is the missing term. There is no free-standing `Prop` parameter in this example. No other unresolved suspect from this audit remains.

## Reviewed false positives

Among all 1,555 Phase III constant types, the audit finds 44 ordinary implicit proof-binder occurrences and one proof-valued instance binder. Their complete names, types and classifications are in `reviewed_implicit_proof_binders.json`.

| Family | Occurrences | Why intentional |
| --- | --- | --- |
| Confirmed example defect | 1 | Missing source term generalised by the elaborator |
| `PieceConnected`, `RouteConnected`, `SiteConnected` generated families | 39 | 33 implicit inherited termination proofs `h`, plus 6 induction/recursion proof arguments `t` |
| `SiteSelection.mk.inj` / `.noConfusion` | 4 | Generated structure-field proofs `nodup` / `nodup'` for the explicit duplicate-free list field |
| `slot_erase_dups_nodup` instance | 1 | `[LawfulBEq A]` is explicitly written in the source; an intentional propositional typeclass |

For each of the three connectivity families, the inherited `h` appears in 11 generated constants: `.below`, `.below.casesOn`, `.below.rec`, `.below.refl`, `.below.step`, `.brecOn`, `.casesOn`, `.rec`, `.recOn`, `.refl` and `.step`. An additional `t` appears in `.below.casesOn` and `.below.rec`. These are consequences of the explicit `(h : Terminates T F)` family parameter, not unknown theorem names. Their source anchors are `CompanionHypergraph.lean:6,27`, `RoutingHypergraph.lean:111,148` and `InteractionBlocks.lean:23,51`.

`SiteSelection` writes `nodup : sites.Nodup` at `InteractionBlocks.lean:10`; generated injection/no-confusion facts legitimately quantify over those proof fields. `GammaSlots.lean:244` explicitly writes both `[BEq A]` and `[LawfulBEq A]` in `slot_erase_dups_nodup`.

Ordinary implicit carriers, indices and endpoints (`A`, `B`, `n`, `i`, `J`, `K`, etc.) are explicitly bound in the relevant source headers or source variable context and survive the no-auto term-name controls. General STAR parameters in the Γ library are explicitly declared `variable (star : Star T F h γ)`; they are intentional hypotheses of those conditional universal results. No new free proposition-variable outer binder was found. None of the 12 private match-equation/splitter helpers introduces a suspicious implicit proof parameter.

## Isolated no-auto source sweep

Each original non-aggregate source is copied byte-for-byte into a fresh diagnostic overlay except for an inserted `set_option autoImplicit false` after its imports. Imports refer to the unchanged compiled release modules. This checks each file's own declarations without globally changing the release or confusing upstream failures with local defects. Every one of the 28 files is checked independently. There are 25 first-pass successes and 3 failures:

- `GammaReturnBoxExamples`: the single unknown term `adjacent_star0`, reproducing the defect.
- `GammaPieces`: unknown universe names `u` and `v` at original line 224, plus dependent recovery errors.
- `GammaSlots`: unknown universe name `u` at original line 244, plus recovery warnings.

The two latter cases are intentional polymorphism: `canonicalBijection {A : Type u} {B : Type v}` and `slot_erase_dups_nodup {A : Type u}`. Separate scratch controls add only `universe u v` while retaining `autoImplicit false`; both complete successfully. Thus 27 files pass the term-name check after this explicit universe control, and one fails for the known missing proof. These controls do not constitute proposed edits to accepted sources. The initial inserted option shifts overlay line numbers by two; reports cite original source line numbers.

| Module | Named theorems checked | No-auto result |
| --- | --- | --- |
| `CompanionHypergraph` | 76 | Pass |
| `CompanionIncidence` | 24 | Pass |
| `GammaFlankingBounds` | 9 | Pass |
| `GammaFlankingExamples` | 8 | Pass |
| `GammaGrowthBinExamples` | 25 | Pass |
| `GammaGrowthBins` | 25 | Pass |
| `GammaPhysicalExamples` | 56 | Pass |
| `GammaPieces` | 52 | Pass after explicit scratch universes |
| `GammaReturn` | 17 | Pass |
| `GammaReturnBoundingBox` | 19 | Pass |
| `GammaReturnBoxExamples` | 10 | Known `adjacent_star0` failure |
| `GammaReturnExamples` | 26 | Pass |
| `GammaReturnFactorisation` | 8 | Pass |
| `GammaReturnFactorisationExamples` | 23 | Pass |
| `GammaReturnOrbitExamples` | 17 | Pass |
| `GammaReturnOrbits` | 27 | Pass |
| `GammaReturnSupport` | 28 | Pass |
| `GammaReturnSupportExamples` | 12 | Pass |
| `GammaSlotExamples` | 12 | Pass |
| `GammaSlots` | 45 | Pass after explicit scratch universes |
| `GammaStar` | 25 | Pass |
| `GammaStarExamples` | 62 | Pass |
| `InteractionBlocks` | 49 | Pass |
| `InteractionBlocksExamples` | 40 | Pass |
| `LocalIncidence` | 35 | Pass |
| `LocalIncidenceExamples` | 20 | Pass |
| `RoutingHypergraph` | 35 | Pass |
| `RoutingHypergraphExamples` | 16 | Pass |
| **Total** | **801** | **One confirmed term-name defect; two universe false positives resolved** |

The aggregate's original imports are checked by the successful isolated 77-job build. It contains no theorem statements of its own. `AutoTrue.lean` reproduces successful generalisation in the original context; `AutoFalse.lean` provides the expected negative control. `CertificateInstantiation.lean` succeeds under the false setting using an anonymous typed application of the existing example to `adjacent_star_positive`.

All fixture outcomes, output hashes and classifications are preserved in `classified_overlay_results.json` and `explicit_universe_controls.json`. Use exit codes and the classified structured diagnostics, not the early helper's narrow plain-`error:` count: Lean also emits labelled `error(lean.unknownIdentifier)` messages. Error-recovery placeholder warnings from failing probes are diagnostic failures, not accepted proofs. No fixture is imported by a deliverable module.

## Verification interpretation and preventive proposals

Fresh exact-signature checks match the complete 1,543-entry frozen Phase III inventory. Fresh transitive foundation checks match all 3,657 frozen combined dependency records and permit only `propext`, `Classical.choice` and `Quot.sound` across all 3,741 loaded project constants. All 29 unchanged Phase III sources pass the original forbidden-token scan. This establishes preservation and kernel trust boundaries; it does not establish intended signature strength merely because the inventories match.

The archived crosswalk and physical-control inventory faithfully contain the erroneous binder. They were generated from the actual theorem type, so their agreement is not an independent assertion that a concrete STAR certificate was supplied. A later approved maintenance change should add independently written expected types, binder-shape checks for concrete examples, negative unknown-identifier tests, and an explicit policy for term/universe automatic binding. Prefer narrowly approved file-level `autoImplicit false` controls with explicit universe declarations as needed; do not apply a blanket option change to archived sources. The exact maintenance scope and preservation rules are in [the proposal](postrelease_adjacent_box_remediation_plan.md).

The successful old 41+59 audit summaries are preserved, not regenerated. Final release-file, index and tag preservation checks are in `final_preservation.json` at the diagnostic root. Only the three authorised new reports are untracked; no source repair, staging or maintenance branch has been created. This audit stops at M1 for human mathematical review.
