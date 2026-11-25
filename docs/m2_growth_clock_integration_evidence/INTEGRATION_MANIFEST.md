# Integration manifest — m2-growth-clock-integration

Source, dependency and provenance manifest of the integration of the M5's unconditional LLRR growth-clock results
into `turmite-lean`. The commission is `docs/m2_growth_clock_integration_instruction_verbatim.md`.

This manifest was written by the subagent (Claude Opus 5.5) in Phase A2. Facts about the M5 were established by the
orchestrating session (Claude Fable 5.2) over read-only SSH. They are cited as such, and its files are under
`provenance/`, `orchestrator_checks/` and `term_correspondence/` of this directory. Every other figure comes from a
file of this directory or an output named here.

## 1. What was integrated

- Nine modules under `TurmiteLean/Highways` add three things to the M2 library:
  - the M5's word walker, with its proved correspondence to the library's parity walker (`ofParity_step`,
    `fast_parity`);
  - the four-colour/eight-colour footprint and area clocks (`footprint_at_offset`, `area_at_offset`,
    `physical_clock`);
  - the crossing clock with its discovery-rank bounds (`return_balance`, `local_hit_clock`, `sharp_zero_clock`,
    `sharp_zero_area`).
- Eight of the modules come from the M5 sources. Five are whole files, one of them with a replaced import line;
  three are reduced to the declarations these results need.
- One module, `VisitedBridge`, is new. It relates the inclusive footprint `Seen` to the walker's `visited` set and
  to the stored `visitedIter`.
- Verification run 2 of the repository verifier compiled all nine modules and audited every constant they define
  (`verifier_runs.txt`, `verify_parity_output.txt`). No tracked file other than `scripts/verify_parity.sh` was
  modified.

The premise `∀ n, 4 * Z n ≤ n * n` of `EdgeClock.sharp_quarter_area` is an **open dynamical bound**. The theorem
takes it as a hypothesis, and nothing in this milestone proves it.

## 2. The M5 side (established by the orchestrating session)

- **Host and atlas.** The host is `liamwelsh@192.168.1.158`, the M5 that the commission names. Its atlas
  repository is `/Users/liamwelsh/Documents/Codex/2026-11-19/consider-the-deep-highway-survey-results/work/turmite-lean`:
  - HEAD `07281f494c25470735f3cd0f076cf25f5a72419c` (the reviewed atlas HEAD), branch `lean/local-frontier-detours`;
  - clean, toolchain `leanprover/lean4:v4.34.1`;
  - the same HEAD, still clean, at the second inventory (22:16:03 GMT).
- **Base commit.** `fa21ae035a476db6c082642f055ffcbf804970b8` is named by the latest proof manifest. It exists in
  the atlas repository. It is not an ancestor of the atlas HEAD, and it is not an object of the M2 repository.
- **Research packages** under `/Volumes/TurmiteData/Research`:
  - the eight that the commission names;
  - `LLRR-triple-test-20261120`, the package of `DebtGrowth.lean`, which `Clock.lean` imports;
  - ten further packages, from which Lean files and reports were fetched for the paper audit only (§8).
- **Library base.** The `TurmiteLean/Parity` tree at the base commit and at the atlas HEAD is
  `f125a89329c9af485c0f27015bb660d21a132f1d` (223 modules). That is the M2 repository's tree at
  `3faac026e20862a7eb5b15ef8b9a8aa6242296f4` (m6-stage7-residual-components), an ancestor of `d16bdf03`.
- **Library snapshots.** Two packages carry a library snapshot under `lean/`. Their non-Highways library files are
  byte-identical to the M2 working tree except `TurmiteLean/Parity/All.lean`.
- **Remote commands.** Every remote command string is in `provenance/remote_commands.txt`.

## 3. Sources used: the 14 modules of `clock/EdgeClock.lean`'s import chain

Paths, sizes and hashes are from the orchestrating session's `provenance/closure_modules.tsv`. Each local copy was
re-hashed here.

| # | module (on the M5) | M5 file under `/Volumes/TurmiteData/Research/` | bytes | SHA-256 | local copy | what became of it |
|---|---|---|---|---|---|---|
| 1 | `TurmiteLean.Highways.WordWalker` | `LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/WordWalker.lean` | 2288 | `cea7e5b6aa0f0f0304361d833c7c709ab74108f97e54fd640e0b2ed48300f535` | same hash | whole file |
| 2 | `TurmiteLean.Highways.PrefixCertificate` | `LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/PrefixCertificate.lean` | 20733 | `a0261a238f89c8a754ee50d885b78fbd0d2aba2e2c868cfaf2c9b9c312e98dde` | same hash | not integrated: highway-certificate machinery, needed only by FourLeftFourRight's no-highway theorems |
| 3 | `TurmiteLean.Highways.Recurrence` | `LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/Recurrence.lean` | 3663 | `ab9c2999dda01336bc677fa9b448284a82223b555f2080ae4d25a97fa013a04c` | same hash | not integrated: translated-tail exclusion, same reason |
| 4 | `TurmiteLean.Highways.PairedReturns` | `LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/PairedReturns.lean` | 14286 | `c32e796549d65f347f9d6f5bc507331d52a7acb27fc3b860604d36b9996abd81` | same hash | not integrated: mirror-symmetric returns of pair-aligned words (imports Parity.ReflectionLap), same reason |
| 5 | `TurmiteLean.Highways.FourLeftFourRight` | `LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/FourLeftFourRight.lean` | 1723 | `1f97d7a9762698cc65f2e0e1058cce52db273f63b6840ccea94323ee2e78fadd` | same hash | reduced: `word` only |
| 6 | `TurmiteLean.Highways.GrowthClock` | `LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/GrowthClock.lean` | 13253 | `c5602b6531d71a92fcdd08bb392f01d4f6f925e15c7852fba3c66fb6839c2c36` | same hash | whole file |
| 7 | `TurmiteLean.Highways.AreaClock` | `LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/AreaClock.lean` | 7846 | `f639e1397a100b6cb06d67d88b04de37860408750635d78b7f66cd7b9bd17861` | same hash | whole file |
| 8 | `TurmiteLean.Highways.ZeroTours` | `LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/ZeroTours.lean` | 6752 | `2d8291f54e10a2f8f82d27bea493b8c438edac5fb0d74596f2e05e878b050f62` | same hash | whole file |
| 9 | `Footprint` | `LLRR-doubling-parallel-20261120/footprint/Footprint.lean` | 14650 | `aa9c65537f9f654ebef6c5f50156193a2f9b4e56cfbfc909221906f4cd62a896` | same hash | not integrated: no integrated result needs any of its declarations |
| 10 | `TourStarts` | `LLRR-doubling-parallel-20261120/footprint/TourStarts.lean` | 13253 | `9c85facc4c6f80f43d487311588ae58c121035fb656e0d140b7306c1eea09516` | same hash | reduced: `R`, `clock_mono`, `index_unique`, `discovery_tour_even`, `physical_offset` and one `#print axioms` line |
| 11 | `Triple` | `LLRR-doubling-parallel-20261120/footprint/Triple.lean` | 11133 | `2877c07d4afa3da6595cba57d29d32fbc9fe0deacbcb476e00190ddc12925eff` | same hash | not integrated: pairs/triples strategy programme |
| 12 | `DebtGrowth` | `LLRR-triple-test-20261120/proof/DebtGrowth.lean` | 4514 | `c25f0121282864d2429666b085bada1e7ae9fc75cba4e75ac82c950a6f7788d3` | same hash | not integrated: debt strategy programme |
| 13 | `Clock` | `LLRR-growth-strategies-20261121/clock/Clock.lean` | 14911 | `dca83194df76a10bb8df90aacd2ef727a69e3c7dd6b6aa62742753e222896506` | same hash | reduced: `Z`, `discoveries_plus_zero` |
| 14 | `EdgeClock` | `LLRR-growth-strategies-20261121/clock/EdgeClock.lean` | 15232 | `e890616c5926bb2ace5826d96a82a2c4cb3ac8a5674bef7f1dde9b893125f87c` | same hash | whole file except the import line |

## 4. Destination modules

| destination file | lines | bytes | SHA-256 | source | import line(s) in the source | import line(s) now | namespace |
|---|---|---|---|---|---|---|---|
| `TurmiteLean/Highways/WordWalker.lean` | 72 | 2288 | `cea7e5b6aa0f0f0304361d833c7c709ab74108f97e54fd640e0b2ed48300f535` | `TurmiteLean.Highways.WordWalker` (whole file) | `TurmiteLean.Parity.Walker` | `TurmiteLean.Parity.Walker` | `TurmiteLean.Highways` |
| `TurmiteLean/Highways/FourLeftFourRight.lean` | 18 | 714 | `715ef04581ce842d26a1de2bca8628621a0a3c158bd541cdfc78434e63bc913e` | `TurmiteLean.Highways.FourLeftFourRight` (reduced) | `TurmiteLean.Highways.PairedReturns` | `TurmiteLean.Highways.WordWalker` | `TurmiteLean.Highways.FourLeftFourRight` |
| `TurmiteLean/Highways/GrowthClock.lean` | 269 | 13253 | `c5602b6531d71a92fcdd08bb392f01d4f6f925e15c7852fba3c66fb6839c2c36` | `TurmiteLean.Highways.GrowthClock` (whole file) | `TurmiteLean.Highways.FourLeftFourRight`, `TurmiteLean.Parity.Returns`, `TurmiteLean.Parity.ConfinedDuration`, `TurmiteLean.Parity.PrefixReconstruction` | `TurmiteLean.Highways.FourLeftFourRight`, `TurmiteLean.Parity.Returns`, `TurmiteLean.Parity.ConfinedDuration`, `TurmiteLean.Parity.PrefixReconstruction` | `TurmiteLean.Highways.GrowthClock` |
| `TurmiteLean/Highways/AreaClock.lean` | 193 | 7846 | `f639e1397a100b6cb06d67d88b04de37860408750635d78b7f66cd7b9bd17861` | `TurmiteLean.Highways.AreaClock` (whole file) | `TurmiteLean.Highways.GrowthClock` | `TurmiteLean.Highways.GrowthClock` | `TurmiteLean.Highways.AreaClock` |
| `TurmiteLean/Highways/ZeroTours.lean` | 163 | 6752 | `2d8291f54e10a2f8f82d27bea493b8c438edac5fb0d74596f2e05e878b050f62` | `TurmiteLean.Highways.ZeroTours` (whole file) | `TurmiteLean.Highways.AreaClock` | `TurmiteLean.Highways.AreaClock` | `TurmiteLean.Highways.ZeroTours` |
| `TurmiteLean/Highways/TourStarts.lean` | 88 | 3570 | `95ed09a2324398bbecdfa2b92f668ee646c4260cf2b3e624708539f6212d01c1` | `TourStarts` (reduced) | `Footprint` | `TurmiteLean.Highways.ZeroTours` | `TurmiteLean.Highways.Footprint` |
| `TurmiteLean/Highways/Clock.lean` | 35 | 1401 | `c22f5abd643c36ca53e6400c1c18f73f2bb3b8679dcf4748beaf93f76cf3bc65` | `Clock` (reduced) | `DebtGrowth` | `TurmiteLean.Highways.TourStarts` | `TurmiteLean.Highways.PrefixClock` |
| `TurmiteLean/Highways/EdgeClock.lean` | 382 | 15253 | `6f5fda56e32507a593188f4ce9ee886a3a9c37be967736eb6a3963dc559a4138` | `EdgeClock` (whole file except the import line) | `Clock` | `TurmiteLean.Highways.Clock` | `TurmiteLean.Highways.EdgeClock` |
| `TurmiteLean/Highways/VisitedBridge.lean` | 75 | 3412 | `a21e21ce59b0d462cd64562a7f1ee7ce51dcf117e3f4ea2e96b842395b1e8a54` | new in this milestone | — | `TurmiteLean.Highways.GrowthClock` | `TurmiteLean.Highways.VisitedBridge` |

- The module name is `TurmiteLean.Highways.<File>`, and every namespace is as in its source.
- `TurmiteLean.lean` and `TurmiteLean/Parity/All.lean` are unchanged, and there is no aggregator module.
- There are two roots: `EdgeClock`, whose chain reaches seven of the other modules, and `VisitedBridge`, which
  imports `GrowthClock`.
- Each reduced module begins, after its import line, with a header doc comment. The comment names its source file
  and SHA-256, and says that its declarations are verbatim and that the omitted ones are listed here (§6 and
  `declaration_map.tsv`).

**Four library-named constants.** The audit of the new modules (`highways_kernel_axiom_audit.txt`,
419 records) selects constants by defining module. Four of them carry `TurmiteLean.Parity` names:

    'TurmiteLean.Parity.exitSide.eq_1' does not depend on any axioms
    'TurmiteLean.Parity.returnTime.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TurmiteLean.Parity.step.eq_1' depends on axioms: [propext]
    'TurmiteLean.Parity.visitCount.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]

- They are auxiliary lemmas that Lean creates on demand, in the module that first needs them, for definitions of
  the library: equation lemmas of `Parity.exitSide`, `Parity.step` and `Parity.visitCount`, and the congruence
  lemma of `Parity.returnTime`.
- `exitSide.eq_1` and `step.eq_1` are defined by `TurmiteLean.Highways.WordWalker`; `returnTime.congr_simp` and
  `visitCount.eq_1` by `TurmiteLean.Highways.GrowthClock`.
- All other constants of the nine modules lie in `TurmiteLean.Highways`.
- None of the four has a record in the committed Parity audit
  (`docs/m6_stage13_reachability_exclusion_evidence/kernel_axiom_audit.txt`), so no module of `Parity.All` defines
  them. The two roots import together with `TurmiteLean.Parity.All` without a name clash.
- Three files show this, all made by the orchestrating session:
  - `orchestrator_checks/olean_foreign_names_out.txt`: the module files read as data, with the constants outside
    `TurmiteLean.Highways` per module;
  - `orchestrator_checks/joint_import_out.txt`: the joint import, with the defining module of each of the four;
  - `term_correspondence/term_status.tsv`: the four are in the M5 build too, with identical type and value.
- The first verification run stopped on the first of them, because the verifier's name pattern admitted only
  `TurmiteLean.Highways` names. The second scripted edit admits them (`verifier_runs.txt`,
  `verify_parity_sh_diff.txt`).
- `inclusion_check_output.txt` checks that the records outside `TurmiteLean.Highways` are exactly these four, and
  that none of them is in the previous Parity audit.

## 5. Dependency closure

- **Modules.** The import closure of the nine new modules has 60 modules: the nine and 51 library modules
  (`orchestrator_checks/new_closure_modules.txt`).
- **Library hashes.** `closure_library_hashes.tsv` lists the 51 library modules. Each row gives the M2 working-tree
  SHA-256, hashed here from the named file, and the SHA-256 of the M5 library snapshot recorded in the session's
  remote list under `LLRR-area-doubling-20261120/lean/`. All 51 are equal.
- **Dropped modules.** Against the 53 library modules of the M5 chain, two are no longer reached:
  `TurmiteLean.Parity.Reflection` and `TurmiteLean.Parity.ReflectionLap`. Neither has an elaboration-affecting
  command (`phase_a/analysis.txt`, §6).
- **Excluded modules.** No closed `Replay` module and not `Parity.All` is in the closure.
- **Foundational modules.** Of the eight that the commission names, 6 are in the closure:
  `Walker`, `History`, `Returns`, `FiniteSupport`, `ConfinedDuration`, `PrefixReconstruction`. Not in it: `VisitFlux`, `VisitFluxSymbols`.
- **Session's own record.** The orchestrating session found the M2's files of all eight to have exactly the hashes
  of the author's cross-host review manifest.

## 6. Kept and omitted declarations

Counts by source module, from `declaration_map.tsv`, which lists every top-level block of the 14 sources with its
status and reason:

| source module | declarations | whole file | kept verbatim | omitted |
|---|---|---|---|---|
| WordWalker | 12 | 12 | 0 | 0 |
| PrefixCertificate | 62 | 0 | 0 | 62 |
| Recurrence | 5 | 0 | 0 | 5 |
| PairedReturns | 36 | 0 | 0 | 36 |
| FourLeftFourRight | 7 | 0 | 1 | 6 |
| GrowthClock | 27 | 27 | 0 | 0 |
| AreaClock | 19 | 19 | 0 | 0 |
| ZeroTours | 17 | 17 | 0 | 0 |
| Footprint | 31 | 0 | 0 | 31 |
| TourStarts | 15 | 0 | 5 | 10 |
| Triple | 15 | 0 | 0 | 15 |
| DebtGrowth | 7 | 0 | 0 | 7 |
| Clock | 25 | 0 | 2 | 23 |
| EdgeClock | 29 | 29 | 0 | 0 |
| **total** | **307** | **104** | **8** | **195** |

- Kept in the reduced modules:
  - `FourLeftFourRight`: `word`;
  - `TourStarts`: `R`, `clock_mono`, `index_unique`, `discovery_tour_even`, `physical_offset`;
  - `Clock`: `Z`, `discoveries_plus_zero`.
- `VisitedBridge` adds four theorems and one private helper (`declaration_map.tsv`, status `new`).
- **Closed-instance evaluations: none kept.** Every `decide` and `rfl` of the kept text is listed in
  `phase_a/kept_decide_rfl.txt` and classified in `phase_a/analysis.txt` §4. None evaluates the trajectory beyond
  the initial state:
  - non-emptiness of the literal words;
  - finite rule-table checks over `Fin 4`, and over symbol × `Fin 3` × `Fin 3` × `Fin 2`;
  - definitional facts at time 0 or stage 0;
  - `0 < 1`;
  - structural steps.
- The omitted closed-instance proofs are `FourLeftFourRight.early_turn_break`, `TourStarts.early_returns`,
  `TourStarts.first_gap`, `Triple.early_two` and `Triple.initial_allowance` (`phase_a/analysis.txt`, §4).

## 7. Same theorem? Three layers of evidence

1. **Identical source text.**
   - The subagent's check is `phase_a/verbatim_check.txt`:
     - whole files SHA-256-identical to the fetched sources;
     - `EdgeClock` identical after line 1;
     - every kept block of a reduced module byte-identical to its source block;
     - every other line of a reduced module classified as import, header comment, namespace/open/end line or blank.
   - The orchestrating session's comparison: `orchestrator_checks/verbatim_check_orch_out.txt`.
2. **Unchanged elaboration context.**
   - Name resolution, subagent: `phase_a/collision_check.txt`. For every identifier of the kept text, no omitted
     declaration was a resolution candidate in the source's namespace and opens: 0 precise hits.
   - Commands, subagent: `phase_a/analysis.txt` §6. The dropped Reflection modules carry no attribute, instance or
     notation, and the dropped `open DebtGrowth (…)` is unused by the kept text.
   - The orchestrating session: `orchestrator_checks/context_check_out.txt` and
     `orchestrator_checks/closure_check_out.txt`.
3. **Identical kernel terms in the two builds** (`term_correspondence/`, the orchestrating session's).
   - The compiled module files of the M5 build and of the M2 build were read as data and compared constant by
     constant.
   - 413 constants are in both builds, and their kind, universe parameters, type and value agree.
   - The 298 constants of the five modules compiled under the same module name are strictly identical.
   - In the three modules that the M5 compiled as root modules, some terms are equal only up to hygienic binder
     names.
   - In `term_status.tsv` the type of every public declaration is `identical`.
   - **Limits, as stated there:** this comparison re-checks no proof, and the M5-compiled files were not checked by
     a kernel on the M2.

**Kernel checks of this milestone.** The pinned Lean checked the nine modules in Phase A (`phase_a/build_outputs.txt`)
and again in verification run 2. The focused nanoda audit of the new roots was run afterwards by the orchestrating
session: `nanoda/README.md` (3,766 declarations checked, no errors).

## 8. Collection record (established by the orchestrating session)

- **Fetched.** `provenance/fetched_files.sha256` lists 483 fetched files, each with the SHA-256 of
  its local copy:
  - 475 source and document files from 19 packages;
  - 8 compiled modules, used for the term comparison only and not integrated.
- **Hash checks.** Every local hash equals a hash taken on the M5 after the fetch, or, for 51 files, the hash
  pinned by the dyadic packages' own input lists. For the eight compiled modules, sizes, times and SHA-256 were read
  on the M5 before and after the fetch (`provenance/olean_before.tsv`, `provenance/olean_after.tsv`).
- **Stationarity.** Two inventories of the eight named packages were started at 22:08:06 and 22:16:03 GMT: 17,258
  files each, identical. The newest modification time over the nine packages is 2026-11-23 22:03:00 UTC.
  `provenance/triple_test_remote_after.sha256` lists the remote SHA-256 of the 17 files fetched from
  `LLRR-triple-test-20261120`.
- **Not fetched:** 596 library-snapshot modules (hash only), 520 `proof/literal` and 32 `proof/compact` Lean
  modules, and all binary, CSV and JSON data other than manifests.
- **Cross-host review copies.** The author's cross-host review directory under
  `/Users/liamwelsh/.codex/.chatgpt-projects/…/review-artifacts/cross-host-20261123` is a read-only reference and
  is not a complete closure. The subagent did not read it.

## 9. Not covered by this manifest

- **Done after this manifest was written** (Phase A2): the focused nanoda audit (`nanoda/`), the paper audit
  (report sections 3 and 4; `paper_audit/`) and the final local commit. At assembly this manifest was changed in
  these two places only (`phase_b/patch_docs.py`).
- **Not checked:**
  - no proof was re-checked against the M5 build, and the M5-compiled files were not kernel-checked on the M2;
  - executable behaviour of the compiled code is not audited.
- **Not integrated:** the declarations listed as omitted in `declaration_map.tsv`:
  - the highway-certificate modules;
  - `Footprint`, `Triple` and `DebtGrowth`;
  - most of `TourStarts` and `Clock`, among them the unconditional `Clock.necessary` and `Clock.quadratic_iff`;
  - the dyadic packages' Lean files fetched for the paper audit.
- **Open:** the premise of `sharp_quarter_area`, stated in §1.
