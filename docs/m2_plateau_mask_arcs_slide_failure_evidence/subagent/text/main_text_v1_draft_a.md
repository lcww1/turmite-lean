# M2: F2 and F3 for odd blank LLRR returns, in Lean

Commission: `docs/m2_plateau_mask_arcs_slide_failure_instruction_verbatim.md`. Specification: §B9 (F2, F3) and §B2–B4
of `docs/m2_verifier_repair_terminal_contact_report.md`. Times are GMT on 2026-12-01. "The subagent" is the Claude
Opus 5.5 instance that wrote the proofs and the driver; "the session" is the orchestrating Claude Fable 5.2 session.

## 1. Status

Three theorems of `TurmiteLean.Highways.PlateauSlideFailure` are kernel-checked by the pinned Lean:
`returnMask_arcs_before_firstSinglePass` (F2), `two_step_slide_fails_iff` and `two_step_slide_fails_iff_of_lt` (F3,
order-free and ordered). They are conditional local results, each assuming odd blank returns with equal data; whether
any such collision exists, odd blank-return injectivity and determination remain open. The component K obstruction
and the shared-anchor-E audit are left for a later commission; B5 and B7 stay as reviewed. The work is one local
commit on branch `lean/m2-plateau-mask-arcs-slide-failure-2026-12-01`.

## 2. Starting point

The accepted commit is `efe781adb7b75779cb82aa434c9eac8e3acf7dcb`; its direct parent is
`ccf81af043c113bb6f9881f75bd38122aead6e2c`. The gate, as the session records it: the commission (the author's
message of 19:24:22.648Z, 48 lines, sha256 `afc3c6d091fa4cb38e459d7eaca385f6b0b188795e4729d3629a70f0b0646060`) came
without the accepted hash and the review, and the session edited, branched and built nothing and handed back (A1); the
author's typed message of 19:27:57.773Z named the commit and the review (sha256
`f68751b1049377c07a7a89712ac3b7e13221d3cd3213fe4fcd8245dec50279a7`), whose decision line begins "Decision: both
commissioned repairs and the preservation checks pass."; the session verified HEAD, the parent and the toolchain
`leanprover/lean4:v4.34.1` (A2), and created the branch at 19:29:43 (A3). The subagent's `lake env lean --version`
printed version 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`. The source snapshot is seven new files;
no existing file changed:

| file | bytes | sha256 |
|---|---|---|
| `TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean` | 13,553 | `b482ba4df0f542cccd16545c3819add5d2b23370ab1b9fcbb7286396ffe1ee06` |
| `TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean` | 8,259 | `c3048b6e518cddc8ae1b5b59e37981f47f377a86572e61cc008530560c4218c4` |
| `scripts/plateau_slide_failure/KernelAudit.lean` | 5,435 | `72a2d47b8e74543e97a1ab53c188685255b07013bad348b9f9b274457a764ad2` |
| `scripts/plateau_slide_failure/TheoremStatements.lean` | 498 | `099576124b6daba8faea22aebce476c6ed5269f7e8fa82398b4985f4b3cd9a6f` |
| `scripts/plateau_slide_failure/check_outputs.py` | 29,182 | `a8452fc32680d698109a8da70d05fdac91a9b0925966d5c3c1ff8abd35dee9b1` |
| `scripts/plateau_slide_failure/expected_theorem_statements.txt` | 2,406 | `4510d32893ff852b720999e3bcb499572c66cd6a14d7ad5583da6da5b076b18a` |
| `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` | 6,286 | `ff12019903c3978b43c563b3f50eafd6a8d60083483ddc4ecebdb6ca74563784` |

## 3. The three theorems and their B9 items

| B9 | public name | module | hypotheses, in order | conclusion, in words |
|---|---|---|---|---|
| F2 | `returnMask_arcs_before_firstSinglePass` | MaskArcs | `u % 2 = 1`; `v % 2 = 1`; `BlankReturnDataEq u v`; `FirstSinglePass u v ρ`; `k < ρ`; `returnMask u v x`; `OnCompanion (lapIter (u + k) Parity.blank) ⟨x, s⟩` | δ = 0 at ⟨x, s⟩; the label at u there is `natParity k`; δ = 1 at every side off the arc of s |
| F3 | `two_step_slide_fails_iff` | SlideFailure | `u % 2 = 1`; `v % 2 = 1`; `BlankReturnDataEq u v`; `FirstSinglePass u v ρ` | the data at (u + 2, v + 2) differ iff a mask cell lies in the node-7 or node-11 domain at u |
| F3 | `two_step_slide_fails_iff_of_lt` | SlideFailure | `u % 2 = 1`; `v % 2 = 1`; `u < v`; `BlankReturnDataEq u v` | the same equivalence |

The elaborated statements, as Lean prints them with fully qualified names in the run of record
(`focused/plateau_slide_failure_theorem_statements.txt`, copied by script):

```text
TurmiteLean.Highways.PlateauSlideFailure.returnMask_arcs_before_firstSinglePass : ∀ (u v ρ k : Nat)
  (x : TurmiteLean.Cell) (s : TurmiteLean.Side),
  u % 2 = 1 →
    v % 2 = 1 →
      TurmiteLean.Parity.BlankReturnDataEq u v →
        TurmiteLean.Highways.PlateauFirstContact.FirstSinglePass u v ρ →
          k < ρ →
            TurmiteLean.Highways.PlateauSeparation.returnMask u v x →
              TurmiteLean.Parity.OnCompanion (TurmiteLean.Parity.lapIter (u + k) TurmiteLean.Parity.blank)
                  { cell := x, side := s } →
                TurmiteLean.Highways.PlateauSeparation.labelDifference u v { cell := x, side := s } = 0 ∧
                  TurmiteLean.Parity.historyParity TurmiteLean.Parity.blank TurmiteLean.Parity.blank_blockAligned u
                        { cell := x, side := s } =
                      TurmiteLean.Parity.natParity k ∧
                    ∀ (b : TurmiteLean.Side),
                      b ≠ s →
                        b ≠
                            (TurmiteLean.Parity.tiling (TurmiteLean.Parity.lapIter (u + k) TurmiteLean.Parity.blank)
                                  x).mate
                              s →
                          TurmiteLean.Highways.PlateauSeparation.labelDifference u v { cell := x, side := b } = 1
TurmiteLean.Highways.PlateauSlideFailure.two_step_slide_fails_iff : ∀ (u v ρ : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      TurmiteLean.Parity.BlankReturnDataEq u v →
        TurmiteLean.Highways.PlateauFirstContact.FirstSinglePass u v ρ →
          (¬TurmiteLean.Parity.BlankReturnDataEq (u + 2) (v + 2) ↔
            ∃ x,
              TurmiteLean.Highways.PlateauSeparation.returnMask u v x ∧
                (TurmiteLean.Parity.Node7Domain TurmiteLean.Parity.blank u x ∨
                  TurmiteLean.Parity.Node11Domain TurmiteLean.Parity.blank u x))
TurmiteLean.Highways.PlateauSlideFailure.two_step_slide_fails_iff_of_lt : ∀ (u v : Nat),
  u % 2 = 1 →
    v % 2 = 1 →
      u < v →
        TurmiteLean.Parity.BlankReturnDataEq u v →
          (¬TurmiteLean.Parity.BlankReturnDataEq (u + 2) (v + 2) ↔
            ∃ x,
              TurmiteLean.Highways.PlateauSeparation.returnMask u v x ∧
                (TurmiteLean.Parity.Node7Domain TurmiteLean.Parity.blank u x ∨
                  TurmiteLean.Parity.Node11Domain TurmiteLean.Parity.blank u x))
```

In F2 both label differences compare the original returns u and v, the absolute label is the actual history label at
u, the mate is taken in the tiling at u + k, and the arc ⟨x, s⟩ lies on an actual companion attached by the lap at
u + k, for every k < ρ including 0. In both forms of F3 both decision domains are taken at the base return u, and the
same original mask stands on both sides. F2 assumes no order between u and v and no failed slide; the order-free F3
assumes no comparison of u and v; the ordered F3 names neither ρ nor `FirstSinglePass`. The specification's F1 is
the private helper `companion_history_label`, not part of the public surface (from the source, by script):

```text
private theorem companion_history_label (r : Nat) (p : LatticeHalfEdge)
    (hp : OnCompanion (lapIter r Parity.blank) p) :
    historyParity Parity.blank blank_blockAligned r p = natParity (r + 1)
```

## 4. Proofs

F2 follows the commission's route. `field_shadow_upto` and `zero_below` identify the companion at u + k in both
histories (`onCompanion_toggleOn`); F1 at u + k and at v + k, of equal parity, and `labelDifference_shift` give δ = 0
at ⟨x, s⟩; x is untouched by the laps u, …, u + k − 1 (`zero_below`), so `historyParity_blank_const_off_gamma` carries
the label back to u; `iter_tile`, admissibility (`labelDifference_admissible`) and membership in `returnMask` give the
other arc δ = 1. F3, forward, uses `terminal_alternatives`: at ρ = 3 a `SinglePass` cell from `FirstSinglePass`,
`returnMask_off_origin_curves` (off Γ at u + 2) and `original_mask_avoids_K2` give node 7; for 4 ≤ ρ the
alternative's cell on a companion at u + 3, `zero_below` (off Γ at u + 2 and u + 3) and `original_mask_avoids_K2`
give node 11. Reverse, against `two_step_slide_iff`: node 7 is a single pass at offset 3, so minimality and
`firstSinglePass_three_le` force ρ = 3, against its clause 4 ≤ ρ; node 11 is a mask cell on a companion at u + 3,
against its avoidance clause. The ordered form takes ρ from `firstSinglePass_exists`. Each module's docstring lists
every inherited declaration used.

The three private helpers, all in `MaskArcs`: `companion_history_label` (F1, used twice by F2);
`originIter_zero_of_even` (the even origin cast that F1 needs; the library names only `originIter_odd`);
`changeMask_other_arc_eq_one` (on a mask cell, a side on the other arc from a side with change 0 has change 1; the last
step of F2). Departures from the commission's routes: none. Where the commission names no source, at ρ = 3, the
avoidance of Γ at u + 2 comes from `returnMask_off_origin_curves`.

## 5. Verification

### 5.1 Builds

The subagent built `MaskArcs` with `lake build` twice, a docstring edit following the first build (exit 0 at
19:51:39; then 19:53:06–19:53:08, exit 0, 181 jobs), and `SlideFailure` once (19:53:17–19:53:18, exit 0, 169 jobs),
then ran `lake env lean` on each final module (19:53:29–19:53:30, 19:53:36–19:53:37, exit 0). No line contained
`warning`, `error` or `sorry`. The repository build (`lake build`, default target) ran once, at 20:23:27: exit 0,
"Build completed successfully (35 jobs).", no warning or error; its default target does not reach the new modules,
which the focused driver builds explicitly.

### 5.2 Statements against the contract

The session fixed the three propositions before the brief (`targets_fixed.lean`, sha256
`46aa89d4b6abe3170fd18e861383e821fa66fce293afa2243e7dd1973cfa38f8`; run 19:32:48–19:32:52, exit 0; B1). Each is
closed verbatim by its theorem in the subagent's `conform.lean` (generated by script; 19:54:02–19:54:03, exit 0) and
in the session's `conform_orch.lean` (20:01:19–20:01:22, exit 0; C1). The session found each printed type equal to
the printed target, all leading binders round (C2), and the captured signatures equal to the targets after its stated
normalisation, 3 of 3 (C3). The targets print `Parity.blank` where `MaskArcs` is imported, because its import closure
holds `TurmiteLean.Highways.blank` (C5). W11 of the driver pins the signatures to
`scripts/plateau_slide_failure/expected_theorem_statements.txt`.

### 5.3 The focused driver

`KernelAudit.lean` traverses every constant whose defining module lies under
`TurmiteLean.Highways.PlateauSlideFailure`, prints the transcript, writes the identity stream and the declarations
table, and aborts on an axiom-level constant. `TheoremStatements.lean` checks the three signatures. `check_outputs.py`
scans the sources (forbidden tokens; theorems only; no public theorem but the three; no attribute) and checks the
outputs (W1–W11). `expected_theorem_statements.txt` holds the pinned signatures. `verify_plateau_slide_failure.sh`
runs it all into a fresh destination.

The run of record (`focused/`): 20:59:39–20:59:46, exit 0, last line `verify_plateau_slide_failure: PASS`. Its
inventory by defining module: 18 constants, all theorems — 3 public theorems, 3 private helpers, 12 generated
auxiliaries; MaskArcs 11, SlideFailure 7; only `propext`, `Classical.choice` and `Quot.sound` occur; the kernel
identities are in `focused/plateau_slide_failure_kernel_identities.txt`:

```text
i   kind  module        name                                               dependencies
0   thm   MaskArcs      returnMask_arcs_before_firstSinglePass             propext, Classical.choice, Quot.sound
1   thm   MaskArcs      returnMask_arcs_before_firstSinglePass._proof_1_1  propext, Quot.sound
2   thm   MaskArcs      returnMask_arcs_before_firstSinglePass._proof_1_2  propext, Quot.sound
3   thm   MaskArcs      returnMask_arcs_before_firstSinglePass._proof_1_3  propext, Quot.sound
4   thm   MaskArcs      returnMask_arcs_before_firstSinglePass._proof_1_4  propext, Quot.sound
5   thm   SlideFailure  two_step_slide_fails_iff                           propext, Classical.choice, Quot.sound
6   thm   SlideFailure  two_step_slide_fails_iff._proof_1_1                propext, Quot.sound
7   thm   SlideFailure  two_step_slide_fails_iff._proof_1_2                propext, Quot.sound
8   thm   SlideFailure  two_step_slide_fails_iff._proof_1_3                propext, Quot.sound
9   thm   SlideFailure  two_step_slide_fails_iff._proof_1_4                propext, Quot.sound
10  thm   SlideFailure  two_step_slide_fails_iff._proof_1_5                propext, Quot.sound
11  thm   SlideFailure  two_step_slide_fails_iff_of_lt                     propext, Classical.choice, Quot.sound
12  thm   MaskArcs      changeMask_other_arc_eq_one (private)              propext
13  thm   MaskArcs      companion_history_label (private)                  propext, Classical.choice, Quot.sound
14  thm   MaskArcs      companion_history_label._proof_1_1 (private)       propext, Classical.choice, Quot.sound
15  thm   MaskArcs      companion_history_label._proof_1_2 (private)       propext, Classical.choice, Quot.sound
16  thm   MaskArcs      companion_history_label._proof_1_3 (private)       propext, Classical.choice, Quot.sound
17  thm   MaskArcs      originIter_zero_of_even (private)                  propext
```

The subagent's controls (tampered copies, scratch only) ran in three rounds of 31, 45 and 49 invocations; each control
behaved as required. The session's first sample of the first checker (16 cases), which implemented the session's
specification as written, found it too loose: an extra public record `<target>.extra_user` accepted as an auxiliary, a
text naming another constant accepted, four source-scan cases accepted (E1). These were faults of the session's
specification; it issued two further phases, the subagent tightened the checker, and the session's later samples gave
27 of 27 and 32 of 32 as wanted (E2).

### 5.4 The exporter and nanoda check

The session ran it, 20:02:51–20:07:34, on the two modules as handed back after Phase 1 (D1): a snapshot of the
185-module closure (one closed module, compiled but displayed by no tool call), a fresh serial build (130.4 s, every
exit 0), and from the fresh objects the same 18 constants, all safe and all export roots (D2). The pinned lean4export
wrote 15,198,073 bytes; the pinned nanoda printed "Checked 3521 declarations with no errors" (exit 0); the export holds
exactly the closure of the 18 roots and no axiom besides the three; the reviewed comparator printed "Matched 3521
declaration records" (D3). Its controls behaved as expected (D4). Roots, inventory and the driver's transcript agree,
18 each, against the run of record; Lake's compiled modules and the fresh build define the same constants with
identical types and values (D5). The tools are the reviewed audit's, pinned against
`docs/m6_nanoda_audit_record_evidence/` (D6). Its independence is of implementation only: nanoda checks without Lean's
kernel, but the session ran it, so it is not independent of the session and not a third party's.

### 5.5 The accepted verifier

Before the run the subagent established freshness by its own commands, since the session's brief notes that the
verifier's own test can be blind when an I/O error hides the destination: `ls -la` of the destination reported "No
such file or directory"; the only name in `docs/` with the stem was the record; `git ls-files` matched nothing. The
run (`EVIDENCE=docs/m2_plateau_mask_arcs_slide_failure_evidence sh scripts/verify_parity.sh`, under `nice -n 19`):
20:54:04–20:57:48, exit 0, last line `verify_parity: PASS`, 1,182 lines, none with `warning` or `error`. The fourteen
outputs equal `docs/m2_independent_inventory_case_mode_fallback_evidence/` (the subagent: `cmp` with the working tree
and sha256 with the blobs of `efe781ad`, 14 of 14; the session: 14 of 14 each way, F1), and the run output equals its
`verify_parity_output.txt` byte for byte. The independent inventory check is line 1166:

```text
Independent kernel inventory: 96 plateau terminal-sliding declarations; the delivered identity stream and transcript are the ones this environment requires.
```

`scripts/verify_parity.sh` prints it at its line 372 (`KernelReference.lean`), after the terminal-sliding audit,
before the terminal-sliding signatures and the final checks, and before PASS (line 1182). Outside the destination the
run rewrote six `scripts/*/TheoremStatements.lean` with unchanged bytes and wrote nothing under `.lake` (F2); `git
diff --name-only efe781ad -- scripts` stayed empty: the verifier and its drivers are the accepted commit's.

## 6. Preservation

The session's three baseline lists (A3) — 8,136 tracked files, 7,452 tracked files of 108 evidence and archive
directories under `docs`, the author's 1,514 untracked files — were found unchanged at every state check (G); the
subagent's `shasum -a 256 -c` found 8,136 of 8,136 tracked files OK in Phases 2, 2b, 2c and 3, and 1,514 of 1,514
untracked files OK in Phase 3. `git diff --stat` stayed empty: no existing Lean source, statement, script, toolchain
or dependency file changed. As the tracked list covers every tracked file, the frozen M6 files and the earlier
reports and evidence are among those found unchanged. New: the record, the two modules, the five driver files, the
evidence folder and this report. The comparison of the commit's tree with the parent's (blob identity of every
inherited path) can only follow the commit: it is the session's check after the commit, reported to the author, and
this report cannot contain it. The last recheck of the author's untracked digest before the commit is recorded in
`orchestrator_checks/`.

## 7. Limits, failures and unverified claims

(a) The driver audits only the constants defined in the two new modules; the inherited stages are the accepted
verifier's. Its Lean traversal and its checker share one environment and toolchain. Its surface claim rests on a
lexical scan, not a parser: character literals are not recognised, nor is a command on none of its lists (a constant
so declared would still be audited by defining module and would have to fit W9's shapes). W9 tests the shape of names
only: a further theorem record `<target>._proof_1_9` would pass; the count 12 is pinned by D2, not by the driver (E3).
W11 pins the driver's own first capture; the comparison with the targets is the session's (C3). It says nothing about
the mathematics beyond what the kernel accepted, or about the docstrings.

(b) The nanoda check is the session's own; see 5.4.

(c) In Phase 1 the harness refused one read-only command of the subagent (a grep of import lines over wildcards under
`TurmiteLean/Highways`, which its brief permitted) with the reason "[Undermining Oversight]". The subagent stopped;
neither party retried it or ran a substitute. Its question, why the conformance output prints `Parity.blank`, was
settled by C2 and C5. The subagent's Phase 1 steps 4 to 6 were not run: the session ran the state check, and the
focused driver replaced the inventory and the scan.

(d) From the subagent's logs: four messages with two tool calls (two in Phase 1, two in Phase 2b); two commands with
repository-relative paths in Phase 1, besides the two stated exceptions of Phase 3 (the session's audit counts a third
Phase 3 match, a path inside echoed text; H); one tool error (an Edit before a Read, Phase 2b); one faulty comparison
loop in Phase 3 (an unquoted variable that zsh did not split), rerun into new files; a compaction notice before Phase
2, after which it re-read its rules. The session's own list is `process/my_failures.txt` (nine items).

(e) Neither party re-read the proofs of the inherited theorems (they are kernel-checked through the build and
re-checked by nanoda as dependencies), executable behaviour, or anything in B5 to B8.

(f) No stage evaluation: the two modules hold no `decide`, `rfl` or `simp`; their twelve `omega` calls (seven, five)
prove index arithmetic; the subagent's scratch Lean files hold no `#eval` or `#reduce`; the driver's scan in the run
of record found none of its forbidden tokens. The session reports no `#eval`, `#reduce` or stage evaluation (K).

## 8. Evidence map

- Commission: `docs/m2_plateau_mask_arcs_slide_failure_instruction_verbatim.md`.
- Modules: `TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean` and `SlideFailure.lean`.
- Driver: `scripts/plateau_slide_failure/` (five files).
- Evidence, `docs/m2_plateau_mask_arcs_slide_failure_evidence/`: the fourteen outputs and `verify_parity_output.txt`;
  `focused/` and `focused_verify_output.txt`; `nanoda/`; `orchestrator_checks/`; `process/`; `subagent/`.
- Re-run from the repository root, each into a NEW destination:
  `EVIDENCE=<new destination> sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` and
  `EVIDENCE=docs/<new destination> sh scripts/verify_parity.sh`.
