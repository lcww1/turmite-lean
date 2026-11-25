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

{{SOURCES_TABLE}}

## 4. Destination modules

{{DEST_TABLE}}

- The module name is `TurmiteLean.Highways.<File>`, and every namespace is as in its source.
- `TurmiteLean.lean` and `TurmiteLean/Parity/All.lean` are unchanged, and there is no aggregator module.
- There are two roots: `EdgeClock`, whose chain reaches seven of the other modules, and `VisitedBridge`, which
  imports `GrowthClock`.
- Each reduced module begins, after its import line, with a header doc comment. The comment names its source file
  and SHA-256, and says that its declarations are verbatim and that the omitted ones are listed here (§6 and
  `declaration_map.tsv`).

**Four library-named constants.** The audit of the new modules (`highways_kernel_axiom_audit.txt`,
{{AUDIT_RECORDS}} records) selects constants by defining module. Four of them carry `TurmiteLean.Parity` names:

{{FOREIGN_LINES}}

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
- **Foundational modules.** Of the eight that the commission names, {{N_FOUND_IN}} are in the closure:
  {{FOUND_IN}}. Not in it: {{FOUND_OUT}}.
- **Session's own record.** The orchestrating session found the M2's files of all eight to have exactly the hashes
  of the author's cross-host review manifest.

## 6. Kept and omitted declarations

Counts by source module, from `declaration_map.tsv`, which lists every top-level block of the 14 sources with its
status and reason:

{{COUNTS_TABLE}}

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
and again in verification run 2. The focused nanoda audit is a later phase.

## 8. Collection record (established by the orchestrating session)

- **Fetched.** `provenance/fetched_files.sha256` lists {{FETCHED_LINES}} fetched files, each with the SHA-256 of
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

- **Not done in this phase:**
  - the focused nanoda audit of the new roots;
  - the paper audit (commission §4–§5);
  - the final local commit.
  These are later phases.
- **Not checked:**
  - no proof was re-checked against the M5 build, and the M5-compiled files were not kernel-checked on the M2;
  - executable behaviour of the compiled code is not audited.
- **Not integrated:** the declarations listed as omitted in `declaration_map.tsv`:
  - the highway-certificate modules;
  - `Footprint`, `Triple` and `DebtGrowth`;
  - most of `TourStarts` and `Clock`, among them the unconditional `Clock.necessary` and `Clock.quadratic_iff`;
  - the dyadic packages' Lean files fetched for the paper audit.
- **Open:** the premise of `sharp_quarter_area`, stated in §1.
