# Adjacent-box remediation plan — proposal only

Date: 2026-10-16. Status: M1 complete; mathematical review required before M2. No step below authorises itself. The immutable v3 release remains at `dbeaf12ec4b9ea21edd35af4c630466b9eb60022`, tagged by annotated object `edc6024be8d8cffe23acdc600d034417af9c8522`.

## Review decision and proposed scope

Approve, amend or reject the independently stated concrete-frame signature in `postrelease_adjacent_box_defect.md` before implementation. It has exactly two outer arguments: explicit `i : Fin 4` and explicit `hi : adjacentGammaFlag i = true`. Both occurrences of the STAR proof argument use the existing closed theorem `TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive`. There is no caller-supplied STAR parameter. The anonymous diagnostic instantiation already demonstrates that this type follows from the released library without any new mathematical assumption.

After separate implementation authorisation, propose the maintenance branch `maintenance/adjacent-box`, created from the immutable v3 commit. The user-suggested branch name is retained; it has not been created. Do not rewrite the release commit or move any existing tag. Limit the mathematical source correction to the single unresolved identifier occurrence at `TurmiteLean/Phase3/GammaReturnBoxExamples.lean:37`:

```diff
-    gammaReturnBox blank adjacent (blank_terminates adjacent) (adjacentGamma 0) adjacent_star0
+    gammaReturnBox blank adjacent (blank_terminates adjacent) (adjacentGamma 0) TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
```

The inferred proof argument to `gammaReturnClass` then comes from this concrete certificate. Preserve the existing `i`/`hi` arguments and proof body (`gamma_return_box_at_entry`, then `adjacent_boxes`). This is a proposed substitution only; no accepted source copy has been patched, even in the diagnostic export. Do not add a new STAR axiom, redefine the frame, change interval/orbit conventions or strengthen geometric hypotheses.

Preventive source-option or verifier changes are separate, explicitly reviewable additions to the maintenance scope. A narrow `autoImplicit false` in the affected example module is a reasonable proposed control: that file requires no new universe declarations in the isolated test. A global option switch is unnecessary for this repair and has legitimate universe effects elsewhere. Do not bundle unrelated refactors or source corrections.

## Independent regression contract

A repair needs more than a successful build or newly generated inventory.

1. **Closed certificate:** check the exact existing STAR theorem with no parameters, and audit its dependencies to exclude the box example. Retain the negative STAR control for the different marking `adjacentGamma 1`; do not silently generalise the positive marking.
2. **Separately written expected type:** write the fully qualified concrete equality from the defect report before inspecting the repaired type. Its STAR arguments are the named existing certificate; its only outer binders are `i` and `hi`. Use an exact type assertion/definitional-equality check of the whole declaration against that independent type, with automatic implicit binding disabled in the test.
3. **Binder shape:** reflect the repaired declaration and require exactly those two explicit outer binders, with no implicit/instance STAR parameter and no unexpected proposition-valued parameter. A convenience application alone can infer implicit arguments from an expected result; it is insufficient to prove the binder was removed. Require both the independent full type check and this explicit arity/visibility check.
4. **Physical meaning:** retain the independent `BoundingBoxExamples.adjacent_boxes` and the universal `gamma_return_box_at_entry` bridge; test the admitted adjacent Γ labels with the explicit certificate and the actual physical bounding box. Do not replace the conclusion with a newly defined predicate that assumes the intended theorem.
5. **Negative elaboration control:** in isolated fixtures, the deliberately unknown proof identifier must fail under `autoImplicit false`; the correct existing certificate must succeed. Keep expected-failure probes out of the accepted kernel inventory.
6. **Whole-family structural check:** rerun all 801 theorem binder/source controls and generated-declaration inspection. Explicitly classify the two legitimate universe cases and the generated connectivity/structure proof binders, rather than accepting an unrestricted allowlist of unknown identifiers.
7. **Foundation audit:** rerun full compilation, original A–C2 and Phase II read-only checks, Phase III exact statements and all transitive kernel dependencies. Retain only the approved foundations. Keep all newly generated evidence separate from historical destinations.

Test expectations must not be derived by reading the repaired theorem's type and then treating that generated text as its own oracle. The archived physical-control inventory did exactly preserve the actual statement, but could not determine that the concrete STAR obligation was missing. Check the independent specification first; capture actual types afterwards for evidence.

## Frozen inventories and the intentional signature change

Preserve the v3 source/evidence bytes, 801-theorem inventory, 1,543-constant inventory, all 3,657 combined dependency records and original 41+59 successful audit records as historical artefacts. Do not overwrite the frozen records to make maintenance verification pass.

A separate maintenance verifier/evidence directory should compare each original name against the immutable v3 baseline. Its narrow exception must name only `TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box`, require that the old type equals the diagnosed three-binder signature, and require that the new type equals the independently approved two-binder signature. Preserve every other original declaration's type individually. Record added regression declarations separately; do not hide differences by comparing only total counts.

The defect has no downstream Lean dependants, so no additional type changes are expected. The new proof may additionally reference the existing positive STAR certificate through its type; compare resulting dependencies explicitly. If any original declaration besides the approved example changes signature, or any unexpected new axiom/dependency change appears, stop and report it. Do not loosen preservation by exempting the whole example module or all STAR-related statements. Transitive allowed-axiom sets may remain the same while a statement changes; keep statement and dependency checks separate.

The historical verifiers remain intact. Some historical writer wrappers intentionally target frozen locations or assert the original stage-specific branch/HEAD. Do not blindly invoke them in a maintenance checkout. Prefer approved read-only audit entry points or a fresh disposable export, and write new outputs only to a fresh maintenance evidence location. A specific verifier adaptation would need separate approval and a narrow documented baseline exception, not silent rewriting of the archived check.

## Proposed gates and later release

| Gate | Evidence needed before proceeding |
| --- | --- |
| Mathematical review | Accept the diagnosis, exact expected type, independent STAR proof and bounded repair scope |
| Separately authorised implementation | New maintenance branch from v3; one approved mathematical-source substitution; independent regression controls |
| Verification review | Fresh full build/audits; exact single-signature difference; all other original types preserved; generated/private constants covered; no proof escapes |
| Archive preparation | Exact staging/hash manifest; old/new source and type records; separate integrity/erratum note; clean whitespace check; approved commit/tag messages |
| Separately authorised maintenance release | Proposed annotated tag `truchet-lean-v3.0.1-adjacent-box` on a new commit; all old tag objects and targets unchanged |
| Separately authorised publication | Confirm private repository visibility before any permitted external write; push only explicitly approved refs |

These are proposed gates, not actions taken by M0/M1. There is no authorisation now to create the branch, perform the substitution, write a verifier, stage, commit, tag, push or submit an issue. The ready-to-submit issue is included in the defect report for later approval. Repository size/history/evidence pruning is outside scope.

The maintenance release note should explain that the old theorem was kernel verified with an unintended implicit concrete STAR parameter, that the required STAR fact was already independently proved, and that no other project declaration depended on the example. It should link to the immutable old release and the new exact-signature regression. Do not describe this as repairing kernel unsoundness or retroactively relabel the old conditional theorem as an independently closed certificate.

## Current completion and limits

M0/M1 delivers three supplementary reports and new ignored diagnostics only. No main theorem has been shown weakened by propagation, and no second auto-introduced proof assumption was found under the complete structural sweep. Broader independent review of all explicit mathematical assumptions is not claimed. Strict read-only access to both protected reference trees continues; the living manuscript acquires no new whole-file or append-only constraint.

Stop now for human mathematical review. M2–M4 remain unstarted.
