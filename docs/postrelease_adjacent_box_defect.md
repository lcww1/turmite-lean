# Post-release adjacent-box defect — M0/M1 record

Date: 2026-10-16. Status: confirmed specification/acceptance defect; diagnosis and proposal only. The accepted Lean sources remain unchanged. Stop for mathematical review after these reports.

## Finding and severity

`TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box` exists. The missing name is **`adjacent_star0`**, used in its statement at `TurmiteLean/Phase3/GammaReturnBoxExamples.lean:37`. With the archived default `autoImplicit` behaviour, Lean generalises that unresolved term into an implicit proof parameter of the concrete STAR proposition. It does not resolve to an imported theorem, notation or intentionally declared local variable.

Classification: a medium-priority formal specification and example-acceptance defect. The example does not itself discharge its concrete STAR obligation. There is no kernel soundness defect, custom axiom or false bounding-box conclusion established by this diagnosis. No other loaded project declaration depends on this example, and the required STAR proof already exists independently. The universal reconstruction results have not inherited this extra parameter.

Strictly, the new binder is **a proof of a fixed proposition**, not a new variable of type `Prop`. Its `BinderInfo` is `implicit`; Lean's proposition test on its type is true. The two intended arguments `i` and `hi` are explicit. The resulting conditional theorem remains kernel verified.

## Release provenance and isolation

Initial Git status was clean. All 3,424 committed payload files matched the approved release hashes. Branch: `phase3-D5-attachments-spec`; HEAD: `dbeaf12ec4b9ea21edd35af4c630466b9eb60022`; tree: `2b20047541b8e3466492897b00ad0581234f467c`. Origin remains `https://github.com/lcww1/turmite-lean.git`; no remote write or issue creation was performed.

| Annotated tag | Tag object | Peeled commit |
| --- | --- | --- |
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |
| `truchet-lean-v3.0-D5a-D5b5b` | `edc6024be8d8cffe23acdc600d034417af9c8522` | `dbeaf12ec4b9ea21edd35af4c630466b9eb60022` |

New diagnostics are under `.lake/postrelease_adjacent_box/20261016T115036Z/` (called the diagnostic root below). A fresh `git archive` export of the immutable commit was built in its `snapshot/` subdirectory. All Lean fixtures are in `snapshot/.lake/diagnostics/`; their outputs are new files at the diagnostic root. No accepted source or historical evidence was used as an output destination. Neither protected reference directory was modified or needed for this source-elaboration investigation. No additional constraint was imposed on the living manuscript.

## Exact source and kernel statement

The archived declaration at lines 36–40 is:

```lean
theorem adjacent_box (i : Fin 4) (hi : adjacentGammaFlag i = true) :
    gammaReturnBox blank adjacent (blank_terminates adjacent) (adjacentGamma 0) adjacent_star0
      (gammaReturnClass _ _ _ _ _ (adjacentGammaInterval i hi)) = adjacentBox := by
  rw [gamma_return_box_at_entry]
  exact adjacent_boxes _
```

The fully qualified kernel type, freshly printed with proof arguments and universes visible, is:

```lean
∀
  {adjacent_star0 :
    TurmiteLean.Phase3.Star TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
      (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)}
  (i : Fin 4) (hi : Eq.{1} (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaFlag i) Bool.true),
  Eq.{1}
    (TurmiteLean.Phase3.gammaReturnBox TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
      (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) adjacent_star0
      (TurmiteLean.Phase3.gammaReturnClass TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
        (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
        (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) adjacent_star0
        (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval i hi)))
    TurmiteLean.BoundingBoxExamples.adjacentBox
```

The leading `{adjacent_star0 : ...}` is the unexpected binder. `Eq.{1}` is the printer's equality universe annotation. The display uses no `⋯` proof elisions; ordinary Lean numeral and equality notation remains. Environment lookup finds the qualified example and `GammaStarExamples.adjacent_star_positive`; it does not find an `adjacent_star0` constant under the unqualified name, the example namespace or the STAR-example namespace. Searching all project Lean sources finds only the unresolved use at line 37. Fresh elaboration of the original import/open context confirms this conclusion without relying solely on name lookup.

## Intended statement and independent STAR evidence

The intended concrete-frame type, specified using the existing certificate rather than copied from the accidental binder, is:

```lean
∀ (i : Fin 4)
  (hi : Eq.{1} (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaFlag i) Bool.true),
  Eq.{1}
    (TurmiteLean.Phase3.gammaReturnBox
      TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
      (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
      TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
      (TurmiteLean.Phase3.gammaReturnClass
        TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
        (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
        (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
        TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
        (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval i hi)))
    TurmiteLean.BoundingBoxExamples.adjacentBox
```

The existing independent theorem is `TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive` (`GammaStarExamples.lean:155–159`), with no outer parameters and exact type:

```lean
TurmiteLean.Phase3.Star TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
  (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
  (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
```

Its proof covers the two actual exchanged cells using `adjacent_cell_cover` (line 150); the first case is reflexivity, and the second uses `adjacent_zero_owner_three` (line 134). The conservative dependency closure contains 270 project constants and does not contain `GammaReturnBoxExamples.adjacent_box`. The negative certificate at line 168 concerns **`adjacentGamma 1`**, a different marking; it does not contradict the positive result for `adjacentGamma 0`.

A disposable anonymous example, checked with `autoImplicit false`, supplies the independently written intended type and closes it by the existing term:

```lean
@TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box
  TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive i hi
```

That diagnostic succeeds without redefining or repairing the archived declaration. Thus the intended conclusion is already derivable from the released library. The archived theorem alone is conditional on a STAR proof; with the independent certificate it yields the intended closed-frame result. Lean proof irrelevance also means that choosing another proof of the same STAR proposition cannot change the mathematical result.

## Controlled reproduction

`AutoTrue.lean` and `AutoFalse.lean` copy the original imports, opens and theorem text into disposable fixtures, changing only the scratch declaration name and setting the elaboration option explicitly. With `true`, the declaration compiles and its printed type contains `{adjacent_star0 : Star ...}`. With `false`, it fails at that term with `Unknown identifier adjacent_star0` and Lean explains that implicit binding is disabled. These are a positive reproduction and an expected negative control, respectively.

The all-module no-auto sweep and its legitimate universe-related failures are documented in [the audit](postrelease_autoimplicit_audit.md). Failed scratch compilations can emit recovery warnings mentioning placeholder terms; they are not accepted proofs or modified release declarations, and are excluded from the successful kernel inventory. The first version of the diagnostic inspector used an unavailable metaprogramming API; its failed log is retained as `declaration_inspection_raw.txt`. The corrected scratch inspector `InspectDeclarationsV2.lean` succeeded; all findings below use that successful run.

## Dependency impact and remaining verified results

Direct constants occurring in each declaration's **type** and **value/proof** were extracted separately from the fresh environment; theorem values were read with `allowOpaque := true`. The search includes all 3,741 loaded project-owned constants, including private generated names. Reverse reachability used the union of both dependency kinds.

| Scope | Dependant declarations |
| --- | --- |
| Direct type dependencies on the affected example | None (0) |
| Direct proof/value dependencies on the affected example | None (0) |
| Transitive dependants in either category | None (0) |
| Statement-level propagation of its extra binder | None |

The complete affected declaration list is therefore the example itself. The plural `TurmiteLean.BoundingBoxExamples.adjacent_boxes` (`BoundingBoxExamples.lean:96`) is a separate physical-box theorem and is a dependency **of** this example. The universal `gamma_return_box_at_entry` and `gamma_return_box_physical` are likewise upstream results; they have their deliberately explicit general STAR hypothesis, not the unintended concrete binder. Their use here does not weaken them. Reconstruction, native-orbit equivalences, support/box reconstruction and growth/bin theorems have no dependency path from this example. Source searches also found no other Lean use of it outside its definition.

The verifier lists the example among S2 physical controls; this is a string-based acceptance check, not a theorem depending on it. The archived exact type inventories, crosswalk and `physical_example_results.json` already contain the unexpected binder. They accurately preserve what Lean proved. Preserving or counting those generated types could not independently check that the example had the intended concrete signature. Those historical records must remain unchanged and this supplementary defect record explains the mismatch.

## Fresh verification and preservation

The isolated export builds successfully: `lake build TurmiteLean.Phase3.All TurmiteLean.Phase2.All` (77 jobs). All 1,543 archived Phase III constant signatures match fresh checks exactly, including all 801 named theorems. All 3,657 archived combined kernel dependency records match individually; the broader fresh foundation check covers 3,741 constants and finds only `propext`, `Classical.choice` and `Quot.sound`, with no project axiom. All 29 Phase III sources pass the unchanged forbidden-token scanner. The successful certificate-instantiation diagnostic confirms the intended concrete conclusion.

The earlier 41-command mathematical audit and 59-command archive audit were not rerun or overwritten. Their summary SHA-256 values remain `d48fdcc86310ceb2d81728aa25abec17f7a1a9eac8a0dd915b7b4c3e97fb9d0b` and `f1594500f6212d5ae0e6aa188b3c878063765280186b39f0afd4aa84fd4ddc02`, respectively. This task's fresh inspection supplements those accepted records; it does not retroactively change their scope or certify the accidental signature as intended.

Final preservation is recorded in `final_preservation.json` at the diagnostic root: all 3,424 release files and the Git index remain unchanged, HEAD/tree/branch/origin and all three tag identities match preflight, and only these three M1 reports are new untracked project files. No Lean/verifier/historical-evidence change, branch, staging, commit, tag, push or external issue was made.

## Candidate correction and residual uncertainty

Proposal only: replace the single unresolved occurrence `adjacent_star0` at line 37 with the existing `adjacent_star_positive` (prefer its fully qualified name), preserving the proof body and the intended `i`/`hi` arguments. Require a separately written closed-frame type assertion and binder-shape test, rather than regenerating an expected type from the repaired declaration. See [the maintenance plan](postrelease_adjacent_box_remediation_plan.md).

No additional suspicious auto-introduced proof binder remains unresolved in the structural sweep. This does not replace independent mathematical review of every one of the 801 theorem specifications: unchanged explicit assumptions can still be mathematically inappropriate, and an exact-type preservation check cannot detect that. The intended concrete-frame signature above and the proposed maintenance boundaries await human approval. No M2 work has begun.

## Ready-to-submit private issue — not submitted

**Title:** Phase III `adjacent_box` silently generalises missing STAR certificate via `autoImplicit`

**Body:**

At release `dbeaf12ec4b9ea21edd35af4c630466b9eb60022` / `truchet-lean-v3.0-D5a-D5b5b`, `TurmiteLean/Phase3/GammaReturnBoxExamples.lean:37` uses the undeclared term `adjacent_star0`. Lean auto-binds it as an implicit proof of `Star blank adjacent (blank_terminates adjacent) (adjacentGamma 0)`, so the concrete example does not itself discharge STAR. This is a specification/acceptance defect, not an unsound kernel proof.

The independent closed theorem `GammaStarExamples.adjacent_star_positive` proves the exact needed STAR proposition. A scratch type-checked instantiation of the released example with that proof establishes the intended concrete box equality. Direct and transitive type/proof dependency searches find no dependants of the example, so no main reconstruction theorem inherits the extra assumption. A structural sweep covers all 801 Phase III theorems, 1,543 archived Phase III constants and 12 additional private auxiliaries; no second unintended proof binder was found.

Proposed maintenance: substitute the existing qualified certificate, add an independently specified concrete-signature regression and binder-shape/unknown-name controls, and publish separate maintenance evidence without altering v3 files or tags. Full diagnostic evidence and limitations are in `docs/postrelease_adjacent_box_defect.md`, `docs/postrelease_autoimplicit_audit.md` and `docs/postrelease_adjacent_box_remediation_plan.md`. Repair, branch creation and external issue creation remain subject to separate authorisation.

## Diagnostic evidence SHA-256

All paths in this table are relative to the diagnostic root; fixtures and their hashes are additionally listed in `evidence_index.json` there. The reports' own final hashes are provided separately to avoid a self-referential record.

| Evidence | SHA-256 |
| --- | --- |
| `preflight.json` | `ebc44a59295e95be38d2aeeccf1ec35a7e7a092fc26df2a85e940cce1730e5fd` |
| `isolated_build.txt` | `0ddcf8ab728893b59dea20d33cdf4253ebb0055a05d0ecd20da6a3a64bfbb824` |
| `declarations.json` | `ab27f5fd70fbf49884324f2cc00cde7b4308948d9707173f40c2686371452407` |
| `declaration_inspection_v2.txt` | `2bc43e2cb08860cdc9fdb4ec4a5ab174622710d6ea935b9575d7d7d1220f0668` |
| `fresh_archived_signatures.txt` | `924d5984f59edada7d09a6ebcc21d92bbe8d5d00da65031c2a80da65fabd7a1b` |
| `kernel_foundations.txt` | `64f90b40ad9503c75f8d444e8e5f992dc618b744f1ffb33d18267f3864f4070a` |
| `theorem_binder_review.json` | `694bcd3163876f1f5f04e94cf52caa914f731adc793019434d7220509377155f` |
| `reviewed_implicit_proof_binders.json` | `c9bf440be91641f68dccd68c566f03dfbeff650da5370c15d5032cda1f1a8ee5` |
| `diagnostics_AutoTrue.txt` | `72517e139cc0d9dc2b2c3f2a383ba47c7827ab6257474d0d52f98aa9f8f19283` |
| `diagnostics_AutoFalse.txt` | `bf128bcee3599d9e04271bfb789e11359691bec70d8589d0e9428d7a44febcf1` |
| `certificate_instantiation.txt` | `db8444c687061560f8c7ea3d3851ce3e1960384a93749796370f6c0180ab24e6` |
| `diagnostic_summary.json` | `d397ef5657fe26bd6f036e5c57ee5ca2a2e1b95fe31f05c3a64f41766282483c` |
| `classified_overlay_results.json` | `5ee0e8587bdfb384518f2a99749af25ca61f2307da62ffd8f29c94b4ba082451` |
| `explicit_universe_controls.json` | `e5f6799c0092324264e7a4975072bb89f4cbd89f26f22ae523453ba889b8a3b8` |
| `coverage.json` | `c7a0d05af7707fe564551938bce2fe9acf77c1f74b911ff2a9ab9e772a9735ea` |
