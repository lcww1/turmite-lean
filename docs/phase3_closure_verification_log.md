# Phase III closure verification log and portable auditor

**BLOCKED — final protected-reference preservation failed.** `vant-hunts/MECHANISM.md` changed during this closure run: approved SHA-256 `7c91471e6e0b2bcb9a0f9e2697bdde2bbf5cd9e4e346639ccc294f9845b0ae7c`, observed SHA-256 `f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995`. Its original 17,975-line prefix remains byte-identical to the approved file; 75 lines were appended (18,050 total), with observed modification time 2026-10-15 21:23:04 UTC. The agent did not write that tree. The other five designated reference hashes, all 3,404 accepted project files, HEAD, index and old tags remain unchanged. Fresh mathematical audits passed, but archival preparation must stop pending human reconciliation of the new whole-file reference version. The new hash is not adopted as an approved baseline. No staging, commit, tag or push is authorised or performed.

**Accepted project bytes and mathematical/cache-free audits PASS; final protected-reference preservation FAIL.** This new log records closure observations without rewriting any historical evidence. Fresh machine outputs are ignored; indispensable summary data, hashes, commands and the complete portable audit algorithm are durable in this file. Original accepted machine inventories remain in the archive and are not regenerated in place.

## 1. Preflight and accepted-baseline provenance

Fresh run: `.lake/phase3_closure/20261015T211756Z`. The path is a run locator, not an archive dependency.

The accepted baseline was reconstructed from `docs/phase3_D5b5b_evidence/completion/project_file_hashes.json`, its scope/Git record, four-file endcap hashes and original D5b.5b preservation chain. Exact reconciliation: 2,569 earlier files with exactly the two approved All/wrapper transformations, plus 835 accepted additions = **3,404 files**. All 3,404 current hashes match; all passing gate output manifests match, the failed original S4 gate remains recorded FAIL, and every new mathematical source matches its passing gate snapshot. The completion endcap does not hash itself; its four entries were verified and its current digest was anchored at closure start.

| Input/observer record | SHA-256 |
|---|---|
| New ignored accepted baseline manifest | `61d078ddd417ff0264e58107ce498fde0cecdb923ec20dd0457964d997f090f2` |
| Approved D5b.5b completion summary | `590e438ee25e5d09769c3aee444dbaf8095a1f49e29c334dd44a08a335e60be7` |
| Approved completion hash endcap | `1b2ace9e2a047148bba093da6f22db02597c83f713ba89cf608b6f226203efb4` |
| Approved D5b.5b report | `dedf0845299408dce732ddbc4c3a45ae33f5d138b0a3336c0e5800d70fe9f152` |
| Accepted final theorem/name inventory | `5dbd680deaa609c3aa23fb6b63a8c59543cdb39a244a2ef73482d73bb9acc2f6` |
| Accepted all-constant types | `924d5984f59edada7d09a6ebcc21d92bbe8d5d00da65031c2a80da65fabd7a1b` |
| Accepted complete recursive kernel records | `919622eed3b1097854739cc236fc2d11ce97efa1e9fe1054e6c9842183906cb2` |
| Current immutable versioned verifier | `ef9d37545ccd7f7f8f4cc7069fbaf81ed2be3f11b7adfb326fc153127456efd4` |
| New portable auditor embedded below | `470a4ca54f48d497d537023a4c17550f128cc5fbe6097406a6df212651655ac1` |

These hashes identify actual bytes, not counts of untracked files. The exhaustive path/digest allowlist is the new staging manifest; the original approved completion records suffice to reconstruct the accepted 3,404-file baseline without this ignored manifest.

Branch remains `phase3-D5-attachments-spec`; HEAD `e6121550c13ce1729e5210407831416f4d57f4ba`; index SHA-256 `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4`. All 871 tracked files match their archived blobs; tracked/staged diffs and tracked/staged whitespace diagnostics are empty. The accepted untracked inventory has 2,533 paths. No staging or history operation was used.

| Annotated archive | Object | Commit target |
|---|---|---|
| v1 A–C2 | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |
| v2 D1–D4b | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |

## 2. Read-only reference provenance

Reference text was read/searched without executing its scripts or writing its trees. These six designated file hashes were checked unchanged during preflight and the completed current-verifier audit; the final check later found the MECHANISM append recorded above; this is not a claim to have constructed an exhaustive content manifest of both entire trees. No command writes `vant-hunts` or `Turmites`, including metadata/caches. The portable proof audit requires neither tree.

| Actual reference path | SHA-256 |
|---|---|
| `/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md` | `7c91471e6e0b2bcb9a0f9e2697bdde2bbf5cd9e4e346639ccc294f9845b0ae7c` |
| `/Users/liamwelsh/Claude/vant-hunts/THEOREM.md` | `2ea5f1b421e0ea4f992c4d86cecab90de7caa1fe8f5f19267ba806089b47365d` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee3_blind_derivation_2026-10-11.md` | `78c92fd2df6914af80406323420c8a87e948b8637faa1bca0397da607f090db2` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee3_report_2026-10-11.md` | `9e94a7767bb2a1df218fe03af463b6052f60b375b01fa27a05f148efc2cb791c` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_blind_derivation_2026-10-11.md` | `5c55985b1c62daf79366754d40be992275382c39285e950f9afd8db07a300995` |
| `/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_report_2026-10-11.md` | `108cc453e578e690330b3fde145866814c2123d8c05c062f4696616795ac2c13` |

The corrected manuscript §§12gj–12gn and all four actual referee3/referee4 report/blind-derivation paths were consulted. THEOREM.md's entry-side convention is the underlying reference interface. Prior Phase I/II closure reports, staging/integrity procedures and Phase III specifications/plans/reports were used as sources/templates, never edited.

## 3. Accepted specification/report inputs

| Accepted input | SHA-256 |
|---|---|
| `docs/phase3_D5a_implementation_plan.md` | `291650b7942bbbbf90bd40df3c4114ddb34ddf99088096957a5990e606526c34` |
| `docs/phase3_D5a_mathematical_specification.md` | `b269cff4827feb422760d3406e45d8b933eefd6c0686fb4249e33f53f9c311c6` |
| `docs/phase3_D5b1_report.md` | `9a4ddfd36e191cc72cd49a84fc72db7462e567411e53406091275367580f2c08` |
| `docs/phase3_D5b2_report.md` | `a19d347aeeee9488e46a8f7b392443ae78a198f4d5b6bff38ed0585b2970adb5` |
| `docs/phase3_D5b3_report.md` | `df6ac11f0c656e1539295960283d9427d18e7dd989e8eea4277db8fcbf8b1476` |
| `docs/phase3_D5b4a_gamma_star_specification.md` | `4ada018ad3920c8c992cf38cd996e78ae02b1e1d7290fadae0b3db98cb90bb7f` |
| `docs/phase3_D5b4a_implementation_plan.md` | `d4d1788346dc706a02cec5f100f973b2a4e149e1522d65e5a5d49391932068eb` |
| `docs/phase3_D5b4b_report.md` | `cd9c1662ef9a1511a6d8df2c0c0d8e04c53fe405dce05dfb8ec6c01c782b506d` |
| `docs/phase3_D5b4c_b_report.md` | `263120faaf57aa10529fc5b3bde5b822af593f25c8671b9cbbb3101720ea5773` |
| `docs/phase3_D5b4c_gamma_return_specification.md` | `128fa033f37f0095b1749cc37b69722d6369b3d75def1fd94aa75056fbcde4b9` |
| `docs/phase3_D5b4c_implementation_plan.md` | `15c34ee7d2532703b3dcdec37d2008085df312b2050ce7b9e9ad498a852c7725` |
| `docs/phase3_D5b5a_geometric_specification.md` | `eb0152c7ec7ccc48d16ddeef0973ae09b2e4b595315bef5fb6e083fe9c5ff2c2` |
| `docs/phase3_D5b5a_implementation_plan.md` | `cb275bf873896e62e3b31356497e5f1323f46a9f2afe0229c91cc48638bd3b2a` |
| `docs/phase3_D5b5b_report.md` | `dedf0845299408dce732ddbc4c3a45ae33f5d138b0a3336c0e5800d70fe9f152` |

## 4. Fresh command records and results

Each command record below has exit code 0, a SHA-256 of its exact output and an observed warning count. Warnings are accepted historical linter/deprecation messages; none is fixed by changing old source. Build-cache replay can repeat a warning. Canonical type/dependency outputs are compared exactly, while timings/build logs describe this run.

### Current versioned Phase III verifier

Output locator: `.lake/phase3_D5b5b/phase3_closure_20261015T211756Z`. Status PASS; 40 commands. Summary SHA-256 `1a734d6b9aeff4206f51a04d40515c60b6c09eb5feb62450128fe2464933354a`.

| Label / exact command | Exit | Warnings | Output SHA-256 |
|---|---:|---:|---|
| `lean_version` — `lean --version` | 0 | 0 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` |
| `lake_version` — `lake --version` | 0 | 0 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` |
| `phase3_build` — `lake build TurmiteLean.Phase3.All` | 0 | 18 | `eb6b2983f0720eaf501b9122d26e51c39e01b1662314e0dee08d13dc735ceaab` |
| `lake_build` — `lake build` | 0 | 0 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` |
| `compile_All` — `lake env lean TurmiteLean/Phase3/All.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_CompanionHypergraph` — `lake env lean TurmiteLean/Phase3/CompanionHypergraph.lean` | 0 | 4 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` |
| `compile_CompanionIncidence` — `lake env lean TurmiteLean/Phase3/CompanionIncidence.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaFlankingBounds` — `lake env lean TurmiteLean/Phase3/GammaFlankingBounds.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaFlankingExamples` — `lake env lean TurmiteLean/Phase3/GammaFlankingExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaGrowthBinExamples` — `lake env lean TurmiteLean/Phase3/GammaGrowthBinExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaGrowthBins` — `lake env lean TurmiteLean/Phase3/GammaGrowthBins.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaPhysicalExamples` — `lake env lean TurmiteLean/Phase3/GammaPhysicalExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaPieces` — `lake env lean TurmiteLean/Phase3/GammaPieces.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturn` — `lake env lean TurmiteLean/Phase3/GammaReturn.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnBoundingBox` — `lake env lean TurmiteLean/Phase3/GammaReturnBoundingBox.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnBoxExamples` — `lake env lean TurmiteLean/Phase3/GammaReturnBoxExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnExamples` — `lake env lean TurmiteLean/Phase3/GammaReturnExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnFactorisation` — `lake env lean TurmiteLean/Phase3/GammaReturnFactorisation.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnFactorisationExamples` — `lake env lean TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnOrbitExamples` — `lake env lean TurmiteLean/Phase3/GammaReturnOrbitExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnOrbits` — `lake env lean TurmiteLean/Phase3/GammaReturnOrbits.lean` | 0 | 4 | `ed650cac294fbef4772910762c70c411fc015fd8dde994a0147af600f04a2f76` |
| `compile_GammaReturnSupport` — `lake env lean TurmiteLean/Phase3/GammaReturnSupport.lean` | 0 | 1 | `175511cbf3b5ddc10a40f9328e0f82747168fea4968d9e14b13d21b04cc90abb` |
| `compile_GammaReturnSupportExamples` — `lake env lean TurmiteLean/Phase3/GammaReturnSupportExamples.lean` | 0 | 4 | `d7cd68bd8d47744489ff42c5d53b6422ab9b86e04dec1d992b17b18987a921db` |
| `compile_GammaSlotExamples` — `lake env lean TurmiteLean/Phase3/GammaSlotExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaSlots` — `lake env lean TurmiteLean/Phase3/GammaSlots.lean` | 0 | 5 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` |
| `compile_GammaStar` — `lake env lean TurmiteLean/Phase3/GammaStar.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaStarExamples` — `lake env lean TurmiteLean/Phase3/GammaStarExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_InteractionBlocks` — `lake env lean TurmiteLean/Phase3/InteractionBlocks.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_InteractionBlocksExamples` — `lake env lean TurmiteLean/Phase3/InteractionBlocksExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_LocalIncidence` — `lake env lean TurmiteLean/Phase3/LocalIncidence.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_LocalIncidenceExamples` — `lake env lean TurmiteLean/Phase3/LocalIncidenceExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_RoutingHypergraph` — `lake env lean TurmiteLean/Phase3/RoutingHypergraph.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_RoutingHypergraphExamples` — `lake env lean TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Phase3StatementChecks` — `lake env lean .lake/phase3_D5b5b/phase3_closure_20261015T211756Z/probes/Phase3StatementChecks.lean` | 0 | 0 | `5dbd680deaa609c3aa23fb6b63a8c59543cdb39a244a2ef73482d73bb9acc2f6` |
| `combined_kernel_audit` — `lake env lean scripts/phase3/KernelAudit.lean` | 0 | 0 | `919622eed3b1097854739cc236fc2d11ce97efa1e9fe1054e6c9842183906cb2` |
| `Phase3AllConstantChecks` — `lake env lean .lake/phase3_D5b5b/phase3_closure_20261015T211756Z/probes/Phase3AllConstantChecks.lean` | 0 | 0 | `924d5984f59edada7d09a6ebcc21d92bbe8d5d00da65031c2a80da65fabd7a1b` |
| `PreservedPhase2StatementChecks` — `lake env lean .lake/phase3_D5b5b/phase3_closure_20261015T211756Z/probes/PreservedPhase2StatementChecks.lean` | 0 | 0 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` |
| `PreservedPhase2AllConstantChecks` — `lake env lean .lake/phase3_D5b5b/phase3_closure_20261015T211756Z/probes/PreservedPhase2AllConstantChecks.lean` | 0 | 0 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` |
| `PreservedArchiveStatementChecks` — `lake env lean .lake/phase3_D5b5b/phase3_closure_20261015T211756Z/probes/PreservedArchiveStatementChecks.lean` | 0 | 0 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` |
| `archive_readonly_verification` — `python3 docs/phase2_closure_evidence/audit_archive.py --root . --out .lake/phase3_D5b5b/phase3_closure_20261015T211756Z/archive_readonly` | 0 | 0 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` |

### Its separate archived read-only audit

Output locator: `.lake/phase3_D5b5b/phase3_closure_20261015T211756Z/archive_readonly`. Status PASS; 59 commands. Summary SHA-256 `7fb79a640673622d0ff62c70ce0fa069cecf957822463b6097928808b4a67811`.

| Label / exact command | Exit | Warnings | Output SHA-256 |
|---|---:|---:|---|
| `lean_version` — `lean --version` | 0 | 0 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` |
| `lake_version` — `lake --version` | 0 | 0 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` |
| `aggregate_build` — `lake build TurmiteLean.Phase2.All` | 0 | 0 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` |
| `archived_build` — `lake build` | 0 | 0 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` |
| `compile_TurmiteLean_Phase2_All` — `lake env lean TurmiteLean/Phase2/All.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_CurrentPermutation` — `lake env lean TurmiteLean/Phase2/CurrentPermutation.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_EntryPorts` — `lake env lean TurmiteLean/Phase2/EntryPorts.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_IntervalBoundingBox` — `lake env lean TurmiteLean/Phase2/IntervalBoundingBox.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples` — `lake env lean TurmiteLean/Phase2/IntervalBoundingBoxExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_IntervalGeometry` — `lake env lean TurmiteLean/Phase2/IntervalGeometry.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_IntervalSupportReconstruction` — `lake env lean TurmiteLean/Phase2/IntervalSupportReconstruction.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_LocalSwitch` — `lake env lean TurmiteLean/Phase2/LocalSwitch.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_LocalSwitchExamples` — `lake env lean TurmiteLean/Phase2/LocalSwitchExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_OrbitReconstruction` — `lake env lean TurmiteLean/Phase2/OrbitReconstruction.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_OrbitReconstructionExamples` — `lake env lean TurmiteLean/Phase2/OrbitReconstructionExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_SegmentPermutation` — `lake env lean TurmiteLean/Phase2/SegmentPermutation.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_SwitchCompatibility` — `lake env lean TurmiteLean/Phase2/SwitchCompatibility.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_SwitchFactorisation` — `lake env lean TurmiteLean/Phase2/SwitchFactorisation.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_AffectedPartition` — `lake env lean TurmiteLean/AffectedPartition.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_AlternatingGraph` — `lake env lean TurmiteLean/AlternatingGraph.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Basic` — `lake env lean TurmiteLean/Basic.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_BoundingBox` — `lake env lean TurmiteLean/BoundingBox.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_BoundingBoxCounterexamples` — `lake env lean TurmiteLean/BoundingBoxCounterexamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_BoundingBoxExamples` — `lake env lean TurmiteLean/BoundingBoxExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_BoundingBoxReconstruction` — `lake env lean TurmiteLean/BoundingBoxReconstruction.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_ComponentCardinality` — `lake env lean TurmiteLean/ComponentCardinality.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Examples` — `lake env lean TurmiteLean/Examples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_ExchangedArcGeometry` — `lake env lean TurmiteLean/ExchangedArcGeometry.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_ExchangedCells` — `lake env lean TurmiteLean/ExchangedCells.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_FiniteCardinality` — `lake env lean TurmiteLean/FiniteCardinality.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_FiniteCycles` — `lake env lean TurmiteLean/FiniteCycles.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_GeometricExamples` — `lake env lean TurmiteLean/GeometricExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_GeometricSkeleton` — `lake env lean TurmiteLean/GeometricSkeleton.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_GeometricSupport` — `lake env lean TurmiteLean/GeometricSupport.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_JoinSplitExamples` — `lake env lean TurmiteLean/JoinSplitExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_JoinSplitIdentity` — `lake env lean TurmiteLean/JoinSplitIdentity.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Lattice` — `lake env lean TurmiteLean/Lattice.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_LocalSurgery` — `lake env lean TurmiteLean/LocalSurgery.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Matching` — `lake env lean TurmiteLean/Matching.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_OrbitCorrespondence` — `lake env lean TurmiteLean/OrbitCorrespondence.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_ReconstructionBijection` — `lake env lean TurmiteLean/ReconstructionBijection.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_ReconstructionConnectivity` — `lake env lean TurmiteLean/ReconstructionConnectivity.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_ReconstructionExamples` — `lake env lean TurmiteLean/ReconstructionExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_SegmentExtraction` — `lake env lean TurmiteLean/SegmentExtraction.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_SegmentGeometry` — `lake env lean TurmiteLean/SegmentGeometry.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_SequentialRepairing` — `lake env lean TurmiteLean/SequentialRepairing.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_SurgeryComputation` — `lake env lean TurmiteLean/SurgeryComputation.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_TilingConnectivity` — `lake env lean TurmiteLean/TilingConnectivity.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_TruchetOrientation` — `lake env lean TurmiteLean/TruchetOrientation.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_TruchetTiles` — `lake env lean TurmiteLean/TruchetTiles.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_UnaffectedComponents` — `lake env lean TurmiteLean/UnaffectedComponents.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean` — `lake env lean TurmiteLean.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Phase2StatementChecks` — `lake env lean .lake/phase2_closure_probes/Phase2StatementChecks.lean` | 0 | 0 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` |
| `ArchiveStatementChecks` — `lake env lean .lake/phase2_closure_probes/ArchiveStatementChecks.lean` | 0 | 0 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` |
| `combined_kernel_audit` — `lake env lean scripts/phase2/KernelAudit.lean` | 0 | 0 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` |
| `Phase2AllConstantChecks` — `lake env lean .lake/phase2_closure_probes/Phase2AllConstantChecks.lean` | 0 | 0 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` |
| `archived_kernel_audit` — `lake env lean scripts/KernelAudit.lean` | 0 | 0 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` |
| `archived_statement_checks` — `lake env lean scripts/TheoremStatements.lean` | 0 | 0 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` |
| `archived_milestone_preservation` — `python3 scripts/verify_preserved_milestones.py` | 0 | 0 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` |

### Cache-free portable Phase III retry

Output locator: `.lake/phase3_closure/20261015T211756Z/cold_copy_retry/.lake/closure_audit`. Status PASS; 41 commands. Summary SHA-256 `1c2f310ffee73b43ec506324cf62ae8500b8c981a4f97c5afb779f32a1d77638`.

| Label / exact command | Exit | Warnings | Output SHA-256 |
|---|---:|---:|---|
| `lean_version` — `lean --version` | 0 | 0 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` |
| `lake_version` — `lake --version` | 0 | 0 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` |
| `aggregate_build` — `lake build TurmiteLean.Phase3.All` | 0 | 18 | `ff6bb2f21542ac1c27cc69e813ebf698c651dcaff2a4d7f71d0e57b53221b0bc` |
| `phase2_aggregate_build` — `lake build TurmiteLean.Phase2.All` | 0 | 0 | `67ba9fbe48a62f69d4243772103d560d92a94238b43697ebfb02f9c831606e69` |
| `root_build` — `lake build` | 0 | 0 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` |
| `compile_All` — `lake env lean TurmiteLean/Phase3/All.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_CompanionHypergraph` — `lake env lean TurmiteLean/Phase3/CompanionHypergraph.lean` | 0 | 4 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` |
| `compile_CompanionIncidence` — `lake env lean TurmiteLean/Phase3/CompanionIncidence.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaFlankingBounds` — `lake env lean TurmiteLean/Phase3/GammaFlankingBounds.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaFlankingExamples` — `lake env lean TurmiteLean/Phase3/GammaFlankingExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaGrowthBinExamples` — `lake env lean TurmiteLean/Phase3/GammaGrowthBinExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaGrowthBins` — `lake env lean TurmiteLean/Phase3/GammaGrowthBins.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaPhysicalExamples` — `lake env lean TurmiteLean/Phase3/GammaPhysicalExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaPieces` — `lake env lean TurmiteLean/Phase3/GammaPieces.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturn` — `lake env lean TurmiteLean/Phase3/GammaReturn.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnBoundingBox` — `lake env lean TurmiteLean/Phase3/GammaReturnBoundingBox.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnBoxExamples` — `lake env lean TurmiteLean/Phase3/GammaReturnBoxExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnExamples` — `lake env lean TurmiteLean/Phase3/GammaReturnExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnFactorisation` — `lake env lean TurmiteLean/Phase3/GammaReturnFactorisation.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnFactorisationExamples` — `lake env lean TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnOrbitExamples` — `lake env lean TurmiteLean/Phase3/GammaReturnOrbitExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaReturnOrbits` — `lake env lean TurmiteLean/Phase3/GammaReturnOrbits.lean` | 0 | 4 | `ed650cac294fbef4772910762c70c411fc015fd8dde994a0147af600f04a2f76` |
| `compile_GammaReturnSupport` — `lake env lean TurmiteLean/Phase3/GammaReturnSupport.lean` | 0 | 1 | `175511cbf3b5ddc10a40f9328e0f82747168fea4968d9e14b13d21b04cc90abb` |
| `compile_GammaReturnSupportExamples` — `lake env lean TurmiteLean/Phase3/GammaReturnSupportExamples.lean` | 0 | 4 | `d7cd68bd8d47744489ff42c5d53b6422ab9b86e04dec1d992b17b18987a921db` |
| `compile_GammaSlotExamples` — `lake env lean TurmiteLean/Phase3/GammaSlotExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaSlots` — `lake env lean TurmiteLean/Phase3/GammaSlots.lean` | 0 | 5 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` |
| `compile_GammaStar` — `lake env lean TurmiteLean/Phase3/GammaStar.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_GammaStarExamples` — `lake env lean TurmiteLean/Phase3/GammaStarExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_InteractionBlocks` — `lake env lean TurmiteLean/Phase3/InteractionBlocks.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_InteractionBlocksExamples` — `lake env lean TurmiteLean/Phase3/InteractionBlocksExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_LocalIncidence` — `lake env lean TurmiteLean/Phase3/LocalIncidence.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_LocalIncidenceExamples` — `lake env lean TurmiteLean/Phase3/LocalIncidenceExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_RoutingHypergraph` — `lake env lean TurmiteLean/Phase3/RoutingHypergraph.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_RoutingHypergraphExamples` — `lake env lean TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Phase3StatementChecks` — `lake env lean .lake/closure_audit/Phase3StatementChecks.lean` | 0 | 0 | `5dbd680deaa609c3aa23fb6b63a8c59543cdb39a244a2ef73482d73bb9acc2f6` |
| `combined_kernel_audit` — `lake env lean scripts/phase3/KernelAudit.lean` | 0 | 0 | `919622eed3b1097854739cc236fc2d11ce97efa1e9fe1054e6c9842183906cb2` |
| `Phase3AllConstantChecks` — `lake env lean .lake/closure_audit/Phase3AllConstantChecks.lean` | 0 | 0 | `924d5984f59edada7d09a6ebcc21d92bbe8d5d00da65031c2a80da65fabd7a1b` |
| `Phase2Names` — `lake env lean .lake/closure_audit/Phase2Names.lean` | 0 | 0 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` |
| `Phase2AdditionalTypes` — `lake env lean .lake/closure_audit/Phase2AdditionalTypes.lean` | 0 | 0 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` |
| `ArchiveNames` — `lake env lean .lake/closure_audit/ArchiveNames.lean` | 0 | 0 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` |
| `archive_readonly` — `python3 docs/phase2_closure_evidence/audit_archive.py --root . --out .lake/closure_audit/archive_readonly` | 0 | 0 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` |

### Its separate archived read-only audit

Output locator: `.lake/phase3_closure/20261015T211756Z/cold_copy_retry/.lake/closure_audit/archive_readonly`. Status PASS; 59 commands. Summary SHA-256 `23ca56ef7b6704973673d4e8f6261f5bcac82d879d449a430dff28fa44d37059`.

| Label / exact command | Exit | Warnings | Output SHA-256 |
|---|---:|---:|---|
| `lean_version` — `lean --version` | 0 | 0 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` |
| `lake_version` — `lake --version` | 0 | 0 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` |
| `aggregate_build` — `lake build TurmiteLean.Phase2.All` | 0 | 0 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` |
| `archived_build` — `lake build` | 0 | 0 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` |
| `compile_TurmiteLean_Phase2_All` — `lake env lean TurmiteLean/Phase2/All.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_CurrentPermutation` — `lake env lean TurmiteLean/Phase2/CurrentPermutation.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_EntryPorts` — `lake env lean TurmiteLean/Phase2/EntryPorts.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_IntervalBoundingBox` — `lake env lean TurmiteLean/Phase2/IntervalBoundingBox.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples` — `lake env lean TurmiteLean/Phase2/IntervalBoundingBoxExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_IntervalGeometry` — `lake env lean TurmiteLean/Phase2/IntervalGeometry.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_IntervalSupportReconstruction` — `lake env lean TurmiteLean/Phase2/IntervalSupportReconstruction.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_LocalSwitch` — `lake env lean TurmiteLean/Phase2/LocalSwitch.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_LocalSwitchExamples` — `lake env lean TurmiteLean/Phase2/LocalSwitchExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_OrbitReconstruction` — `lake env lean TurmiteLean/Phase2/OrbitReconstruction.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_OrbitReconstructionExamples` — `lake env lean TurmiteLean/Phase2/OrbitReconstructionExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_SegmentPermutation` — `lake env lean TurmiteLean/Phase2/SegmentPermutation.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_SwitchCompatibility` — `lake env lean TurmiteLean/Phase2/SwitchCompatibility.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Phase2_SwitchFactorisation` — `lake env lean TurmiteLean/Phase2/SwitchFactorisation.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_AffectedPartition` — `lake env lean TurmiteLean/AffectedPartition.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_AlternatingGraph` — `lake env lean TurmiteLean/AlternatingGraph.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Basic` — `lake env lean TurmiteLean/Basic.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_BoundingBox` — `lake env lean TurmiteLean/BoundingBox.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_BoundingBoxCounterexamples` — `lake env lean TurmiteLean/BoundingBoxCounterexamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_BoundingBoxExamples` — `lake env lean TurmiteLean/BoundingBoxExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_BoundingBoxReconstruction` — `lake env lean TurmiteLean/BoundingBoxReconstruction.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_ComponentCardinality` — `lake env lean TurmiteLean/ComponentCardinality.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Examples` — `lake env lean TurmiteLean/Examples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_ExchangedArcGeometry` — `lake env lean TurmiteLean/ExchangedArcGeometry.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_ExchangedCells` — `lake env lean TurmiteLean/ExchangedCells.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_FiniteCardinality` — `lake env lean TurmiteLean/FiniteCardinality.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_FiniteCycles` — `lake env lean TurmiteLean/FiniteCycles.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_GeometricExamples` — `lake env lean TurmiteLean/GeometricExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_GeometricSkeleton` — `lake env lean TurmiteLean/GeometricSkeleton.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_GeometricSupport` — `lake env lean TurmiteLean/GeometricSupport.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_JoinSplitExamples` — `lake env lean TurmiteLean/JoinSplitExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_JoinSplitIdentity` — `lake env lean TurmiteLean/JoinSplitIdentity.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Lattice` — `lake env lean TurmiteLean/Lattice.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_LocalSurgery` — `lake env lean TurmiteLean/LocalSurgery.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_Matching` — `lake env lean TurmiteLean/Matching.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_OrbitCorrespondence` — `lake env lean TurmiteLean/OrbitCorrespondence.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_ReconstructionBijection` — `lake env lean TurmiteLean/ReconstructionBijection.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_ReconstructionConnectivity` — `lake env lean TurmiteLean/ReconstructionConnectivity.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_ReconstructionExamples` — `lake env lean TurmiteLean/ReconstructionExamples.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_SegmentExtraction` — `lake env lean TurmiteLean/SegmentExtraction.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_SegmentGeometry` — `lake env lean TurmiteLean/SegmentGeometry.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_SequentialRepairing` — `lake env lean TurmiteLean/SequentialRepairing.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_SurgeryComputation` — `lake env lean TurmiteLean/SurgeryComputation.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_TilingConnectivity` — `lake env lean TurmiteLean/TilingConnectivity.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_TruchetOrientation` — `lake env lean TurmiteLean/TruchetOrientation.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_TruchetTiles` — `lake env lean TurmiteLean/TruchetTiles.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean_UnaffectedComponents` — `lake env lean TurmiteLean/UnaffectedComponents.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `compile_TurmiteLean` — `lake env lean TurmiteLean.lean` | 0 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Phase2StatementChecks` — `lake env lean .lake/phase2_closure_probes/Phase2StatementChecks.lean` | 0 | 0 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` |
| `ArchiveStatementChecks` — `lake env lean .lake/phase2_closure_probes/ArchiveStatementChecks.lean` | 0 | 0 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` |
| `combined_kernel_audit` — `lake env lean scripts/phase2/KernelAudit.lean` | 0 | 0 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` |
| `Phase2AllConstantChecks` — `lake env lean .lake/phase2_closure_probes/Phase2AllConstantChecks.lean` | 0 | 0 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` |
| `archived_kernel_audit` — `lake env lean scripts/KernelAudit.lean` | 0 | 0 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` |
| `archived_statement_checks` — `lake env lean scripts/TheoremStatements.lean` | 0 | 0 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` |
| `archived_milestone_preservation` — `python3 scripts/verify_preserved_milestones.py` | 0 | 0 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` |

The current verifier passed **40+59** commands. The portable retry passed **41+59**, explicitly building both Phase III and Phase II aggregates before probes. Both reproduced 1,169 named types, 801 theorems, all 1,543 Phase III constant types and 3,657 recursive dependency records; the portable run also counted all 374 generated Phase III constants. Non-Phase-III records remain exactly 2,114. The separate archived audits reproduce original 738 signatures and 1,552 records byte-for-byte. No external Lake package is present.

Only `propext`, `Classical.choice`, `Quot.sound` are permitted. Every project axiom declaration is rejected by the Lean environment audit. Recursive scans cover proof modules, scripts and generated/historical Lean probes; placeholders, custom assumptions and equivalent escapes are rejected. The portable protocol also rejects top-level opaque proof shortcuts. Concrete finite helper premises are discharged in actual physical controls; expected Python numbers do not enter theorem hypotheses.

### Preserved new protocol failure

The first new cold-copy attempt is kept at `cold_copy/.lake/closure_audit` within the ignored closure run. It successfully built Phase III/root and compiled every Phase III module, but its first statement probe failed because `TurmiteLean.Phase2.All.olean` had not explicitly been built. This was a dependency in the new observer protocol. Accepted files remained hash-identical and no Lean proof was rejected. Its FAIL summary and initial portable script are retained; only the new ignored protocol was corrected. A second copy with no `.git` or `.lake` at start passed the complete corrected protocol. No historical verifier was weakened or amended.

Initial FAIL summary SHA-256: `ef97a63307cb2bcf7b5fc5373af13c05cfadc7008e2c694f1c16482be06673ad`. Initial observer script SHA-256: `d20cf07ffa5a8b22b5806d0712e01d1a240c8f21749e1f610109b484ac24cb8b`. Passing cold summary SHA-256: `1c2f310ffee73b43ec506324cf62ae8500b8c981a4f97c5afb779f32a1d77638`.

## 5. Reproduction without ignored files or original Git state

Prerequisites: Lean 4.34.1/Lake, POSIX shell, Python 3.9+ standard library, UTF-8. Use a new extracted/copy tree containing exactly the proposed allowlist. The current historical versioned verifier intentionally checks old HEAD/index/tags; it is not the portable post-commit entry point. No historical evidence-writing wrapper should be invoked.

Extract the marked Python block below to the new tree's `.lake/phase3_portable_audit.py`; its exact SHA-256 must equal the value in §1. For example, from the extracted tree:

```sh
mkdir -p .lake
python3 - <<'PYEXTRACT'
from pathlib import Path
import hashlib
lines = Path('docs/phase3_closure_verification_log.md').read_text().splitlines(keepends=True)
begin = lines.index('<!-- BEGIN PHASE3 PORTABLE AUDITOR -->' + chr(10))
end = lines.index('<!-- END PHASE3 PORTABLE AUDITOR -->' + chr(10))
assert lines[begin + 1].strip() == '```python'
assert lines[end - 1].strip() == '```'
block = ''.join(lines[begin + 2:end - 1])
path = Path('.lake/phase3_portable_audit.py')
path.write_text(block)
print(hashlib.sha256(path.read_bytes()).hexdigest())
PYEXTRACT
PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 python3 .lake/phase3_portable_audit.py --root . --out .lake/phase3_fresh_portable_audit
```

Use a fresh output path every time. The auditor verifies all 3,404 accepted input bytes from durable completion records, compiles both aggregates and root, enumerates actual declarations, compares all exact named/generated types and transitive records, scans nested sources/probes, checks physical certificates and executes the 59-command archived read-only auditor. Child environments remove custom Lean/Python search paths. No Git metadata or external reference tree is consulted. It writes only disposable probes/logs/build artefacts inside the selected tree.

The passing cache-free proof build used the 3,404 accepted files. Final payload synchronization was NOT reached: the final reference-preservation check failed first. The candidate has 3,411 paths, but no complete cold-payload synchronization or passing final release seal is claimed. The ignored final observer record is BLOCKED and retains the reference discrepancy. The externally supplied staging-manifest digest anchors its self row; no self-referential hash is asserted. These observer-only final checks do not require repeating unchanged Lean proofs.

<!-- BEGIN PHASE3 PORTABLE AUDITOR -->
```python
"""Portable read-only mathematical audit extracted from the Phase III closure log.

No original Git state, ignored file, compiler cache or reference tree is needed.
Outputs and generated probes must use a fresh location within the selected root.
"""
import sys
sys.dont_write_bytecode = True
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--root', type=Path, default=Path.cwd())
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    root = args.root.resolve()
    out = args.out.resolve()
    assert out.is_relative_to(root / '.lake') and not out.exists(), 'Fresh ignored project output required'
    out.mkdir(parents=True)
    sys.path.insert(0, str(root / 'scripts'))
    sys.path.insert(0, str(root / 'scripts/phase3'))
    import verify_phase2 as v
    import verify_D5b1 as d1
    assert v.ROOT == root and d1.ROOT == root
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    final = root / 'docs/phase3_D5b5b_evidence/final'
    completion = root / 'docs/phase3_D5b5b_evidence/completion'
    old = json.loads((completion / 'project_file_hashes.json').read_text())
    expected = dict(old['accepted_baseline_sha256'])
    for p, entry in old['actual_changed_sha256'].items():
        assert expected[p] == entry['accepted']
        expected[p] = entry['current']
    expected.update(old['new_file_sha256_excluding_completion_metadata'])
    endcap = json.loads((completion / 'output_hashes.json').read_text())
    assert set(endcap) == {'per_gate_integrity.json', 'project_file_hashes.json', 'scope_and_git_state.json', 'verification_summary.json'}
    for p, h in endcap.items():
        assert sha(completion / p) == h
        expected[str((completion / p).relative_to(root))] = h
    expected[str((completion / 'output_hashes.json').relative_to(root))] = sha(completion / 'output_hashes.json')
    assert len(expected) == 3404
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PYTHONUTF8='1', GIT_OPTIONAL_LOCKS='0')
    for key in ['LEAN_PATH', 'LEAN_SRC_PATH', 'PYTHONPATH', 'PYTHONHOME']:
        env.pop(key, None)
    summary = {'status': 'RUNNING', 'root': str(root), 'commands': [], 'git_metadata_required': False,
               'protected_reference_trees_required': False, 'historical_writer_wrappers_run': False}

    def preserve():
        for p, h in expected.items():
            assert sha(root / p) == h, 'Changed accepted input: ' + p

    def save():
        v.write_json(out / 'verification_summary.json', summary)

    def run(label, command):
        start = datetime.now(timezone.utc).isoformat()
        timer = time.monotonic()
        result = subprocess.run(command, cwd=root, env=env, capture_output=True)
        output = result.stdout + result.stderr
        p = out / (label + '.txt')
        p.write_bytes(output)
        summary['commands'].append({'label': label, 'command': command, 'exit_code': result.returncode,
                                    'started_utc': start, 'seconds': round(time.monotonic() - timer, 3),
                                    'output_sha256': sha(p), 'warnings': output.decode().count('warning:')})
        save()
        assert result.returncode == 0, label + ': ' + output.decode()[-6000:]
        preserve()
        print(label + ': PASS', flush=True)
        return output.decode()

    def probe(label, names):
        p = out / (label + '.lean')
        p.write_text('import TurmiteLean.Phase3.All\nimport TurmiteLean.Phase2.All\n\n' +
                     ''.join('#check @' + name + '\n' for name in names))
        v.scan([p])
        return v.signatures(run(label, ['lake', 'env', 'lean', str(p.relative_to(root))]))

    try:
        preserve()
        assert 'version 4.34.1' in run('lean_version', ['lean', '--version'])
        run('lake_version', ['lake', '--version'])
        run('aggregate_build', ['lake', 'build', 'TurmiteLean.Phase3.All'])
        run('phase2_aggregate_build', ['lake', 'build', 'TurmiteLean.Phase2.All'])
        run('root_build', ['lake', 'build'])
        sources = sorted((root / 'TurmiteLean/Phase3').rglob('*.lean'))
        scan = sorted((root / 'TurmiteLean').rglob('*.lean')) + [root / 'TurmiteLean.lean'] + sorted((root / 'scripts').rglob('*.lean')) + sorted((root / 'docs').rglob('*.lean'))
        v.scan(scan)
        assert not any(re.search(r'(?m)^\s*(?:private\s+|protected\s+)?opaque\b', p.read_text()) for p in scan)
        named = d1.declarations(sources)
        assert named == json.loads((final / 'phase3_declarations.json').read_text())
        assert len(named) == 1169 and sum(d['kind'] == 'theorem' for d in named) == 801
        for p in sources:
            run('compile_' + p.stem, ['lake', 'env', 'lean', str(p.relative_to(root))])
        types = probe('Phase3StatementChecks', [d['name'] for d in named])
        assert types == v.signatures((final / 'Phase3StatementChecks.txt').read_text())
        audit_text = run('combined_kernel_audit', ['lake', 'env', 'lean', 'scripts/phase3/KernelAudit.lean'])
        records = v.audit_records(audit_text)
        assert records == v.audit_records((final / 'combined_kernel_audit.txt').read_text()) and len(records) == 3657
        assert audit_text.encode() == (final / 'combined_kernel_audit.txt').read_bytes()
        phase3 = {n: a for n, a in records.items() if n.startswith('TurmiteLean.Phase3.')}
        assert len(phase3) == 1543
        all_types = probe('Phase3AllConstantChecks', list(phase3))
        assert all_types == v.signatures((final / 'Phase3AllConstantChecks.txt').read_text())
        assert len(set(phase3) - {d['name'] for d in named}) == 374
        phase2 = root / 'docs/phase2_D4b_evidence/final'
        assert {n: a for n, a in records.items() if not n.startswith('TurmiteLean.Phase3.')} == v.audit_records((phase2 / 'combined_kernel_audit.txt').read_text())
        for label, p, count in [('Phase2Names', phase2 / 'Phase2StatementChecks.txt', 466),
                                 ('Phase2AdditionalTypes', phase2 / 'Phase2AllConstantChecks.txt', 562),
                                 ('ArchiveNames', root / 'docs/closure_evidence/c2_theorem_statements.txt', 738)]:
            baseline = v.signatures(p.read_text())
            assert len(baseline) == count and probe(label, list(baseline)) == baseline
        physical = json.loads((final / 'physical_example_results.json').read_text())
        assert physical['status'] == 'KERNEL_PASS'
        for entries in physical['physical_certificates_by_checkpoint'].values():
            for n, statement in entries.items():
                assert types[n] == statement and n in records
        run('archive_readonly', ['python3', 'docs/phase2_closure_evidence/audit_archive.py', '--root', '.', '--out', str((out / 'archive_readonly').relative_to(root))])
        archived = json.loads((out / 'archive_readonly/verification_summary.json').read_text())
        assert archived['status'] == 'PASS' and len(archived['commands']) == 59
        assert not json.loads((root / 'lake-manifest.json').read_text())['packages']
        preserve()
        summary.update(status='PASS', accepted_files_preserved=3404, phase3_named=1169, phase3_theorems=801,
                       phase3_generated_constants=374, phase3_records=1543, combined_records=3657,
                       non_phase3_records=2114, archived_signatures=738, archived_records=1552,
                       archived_readonly_commands=59, allowed_foundations=sorted(v.FOUNDATIONS),
                       audit_script_sha256=sha(Path(__file__).resolve()), library_packages=[],
                       named_types_exact=True, all_constant_types_exact=True, recursive_kernel_records_exact=True)
        save()
        v.write_json(out / 'output_hashes.json', {str(p.relative_to(out)): sha(p) for p in sorted(out.rglob('*')) if p.is_file()})
        print('PASS: portable Phase III closure audit', flush=True)
    except Exception as error:
        summary.update(status='FAIL', error=str(error))
        save()
        raise


if __name__ == '__main__':
    main()
```
<!-- END PHASE3 PORTABLE AUDITOR -->

## 6. Final preparation checks

Final baseline/payload/whitespace observations are in `.lake/phase3_closure/20261015T211756Z/final_preparation_integrity.json`. The staging manifest explicitly allowlists 3,411 paths; all 871 inherited files are unchanged, all 2,540 additions are explicit, no tracked modification/deletion is proposed, and no protected/ignored/Finder/Git path is included. All historical failed and passing records remain intact. Actual staging/tree checks remain for the separately authorised archival step.

The proposed v3 tag is checked absent; both old annotated tags and the old HEAD/index remain unchanged. No commit-ready claim depends on the missing Phase II object from the first new observer attempt: the corrected cache-free protocol has passed. Manuscript suggestions remain proposals. No staging, commit, tag, push, reset, clean-up or next milestone is performed.

## 7. Final stop record — protected-reference change

The final observer stopped inside the unchanged `verify_D5b5.preserve`/`verify_D5b1.preserve` check with `Changed protected reference: /Users/liamwelsh/Claude/vant-hunts/MECHANISM.md`. The FAIL is retained in the ignored observer command record; `final_reference_discrepancy.json` records old/new hashes, all six reference observations, index/HEAD and unchanged project bytes. No later mathematical check, reference-baseline update or archival action is undertaken. The seven new documents are marked BLOCKED, with only document/hash bookkeeping completed to avoid leaving a misleading PASS proposal. Final observer status is BLOCKED, not PASS.
