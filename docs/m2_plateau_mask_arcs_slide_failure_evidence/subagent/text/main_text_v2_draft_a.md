# M2: F2 and F3 for odd blank LLRR returns, in Lean

Commission: `docs/m2_plateau_mask_arcs_slide_failure_instruction_verbatim.md`. Specification: §B9 and §B2–B4 of
`docs/m2_verifier_repair_terminal_contact_report.md`. Times are GMT on 2026-12-01. "The subagent" (Claude Opus 5.5)
wrote the proofs and the driver; "the session" (Claude Fable 5.2) orchestrated. Bracketed items A1 to K are the
session's figures in `process/briefs/session_figures_phase4.txt` of the evidence folder; items L to P are in
`process/briefs/phase5/session_review_of_main_text_v1.txt`.

## 1. Status

Three theorems of `TurmiteLean.Highways.PlateauSlideFailure` are kernel-checked by the pinned Lean:
`returnMask_arcs_before_firstSinglePass` (F2), `two_step_slide_fails_iff` and `two_step_slide_fails_iff_of_lt` (F3,
order-free and ordered). They are conditional local results, each assuming odd blank returns with equal data; whether
any such collision exists, odd blank-return injectivity and determination remain open. The component K obstruction
and the shared-anchor-E audit are left for a later commission; B5 and B7 stay as reviewed. The work is one local
commit on branch `lean/m2-plateau-mask-arcs-slide-failure-2026-12-01`.

## 2. Starting point

The accepted commit is `efe781adb7b75779cb82aa434c9eac8e3acf7dcb`; its direct parent is
`ccf81af043c113bb6f9881f75bd38122aead6e2c`. As the session records the gate: the commission (sha256
`afc3c6d091fa4cb38e459d7eaca385f6b0b188795e4729d3629a70f0b0646060`) arrived at 19:24:22.648Z without the accepted
hash and the review, and the session edited nothing, created no branch, built nothing and handed back (A1); the
author's typed message of 19:27:57.773Z named the commit and the review, whose decision line begins "Decision: both
commissioned repairs and the preservation checks pass."; the session verified HEAD, the parent and the toolchain
`leanprover/lean4:v4.34.1` (A2) and created the branch at 19:29:43 (A3). The source snapshot is seven new files; no
existing file changed:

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
| F2 | `returnMask_arcs_before_firstSinglePass` | MaskArcs | `u % 2 = 1`; `v % 2 = 1`; `BlankReturnDataEq u v`; `FirstSinglePass u v ρ`; `k < ρ`; `returnMask u v x`; `OnCompanion (lapIter (u + k) Parity.blank) ⟨x, s⟩` | `labelDifference u v` is 0 at ⟨x, s⟩; the label at u there is `natParity k`; the difference is 1 at every side off the arc of s |
| F3 | `two_step_slide_fails_iff` | SlideFailure | `u % 2 = 1`; `v % 2 = 1`; `BlankReturnDataEq u v`; `FirstSinglePass u v ρ` | data at (u + 2, v + 2) differ iff a mask cell is in the node-7 or node-11 domain at u |
| F3 | `two_step_slide_fails_iff_of_lt` | SlideFailure | `u % 2 = 1`; `v % 2 = 1`; `u < v`; `BlankReturnDataEq u v` | the same equivalence |

The statements as Lean prints them, with fully qualified names, in the run of record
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

In F2 both label differences compare the original returns u and v, the absolute label is the history label at u, the
mate is taken in the tiling at u + k, and ⟨x, s⟩ lies on an actual companion attached by the lap at u + k, for every
k < ρ including 0. In F3 both decision domains are taken at the base return u, and the same original mask serves both
directions. F2 assumes no order between u and v and no failed slide; the order-free F3 no comparison of u and v; the
ordered F3 names neither ρ nor `FirstSinglePass`. The specification's F1 is the private helper
`companion_history_label`, outside the public surface (from the source, by script):

```text
private theorem companion_history_label (r : Nat) (p : LatticeHalfEdge)
    (hp : OnCompanion (lapIter r Parity.blank) p) :
    historyParity Parity.blank blank_blockAligned r p = natParity (r + 1)
```

## 4. Proofs

F2: `field_shadow_upto` and `zero_below` identify the companion at u + k in both histories (`onCompanion_toggleOn`);
F1 at u + k and v + k and `labelDifference_shift` give δ = 0 at ⟨x, s⟩, where δ = `labelDifference u v`;
`historyParity_blank_const_off_gamma` carries the label back to u over laps that leave x untouched (`zero_below`);
`iter_tile`, `labelDifference_admissible` and membership in `returnMask` give the other arc δ = 1. F3, forward,
through `terminal_alternatives`: at ρ = 3 a `SinglePass` cell from `FirstSinglePass`, `returnMask_off_origin_curves`
and `original_mask_avoids_K2` give node 7; for 4 ≤ ρ the alternative's cell on a companion at u + 3, `zero_below` and
`original_mask_avoids_K2` give node 11. Reverse, against `two_step_slide_iff`: node 7 is a single pass at offset 3,
so minimality and `firstSinglePass_three_le` force ρ = 3, against 4 ≤ ρ; node 11 gives a mask cell on a companion at
u + 3, against the avoidance clause. The ordered form takes ρ from `firstSinglePass_exists`. The module docstrings
name the inherited declarations; the session confirmed their 59 attributions (C4).

Private helpers, all in `MaskArcs`: `companion_history_label` (F1, used twice by F2); `originIter_zero_of_even` (the
even origin cast F1 needs; the library names only `originIter_odd`); `changeMask_other_arc_eq_one` (the last step of
F2). Departures from the commission's routes: none; at ρ = 3, where the commission names no source, the avoidance of Γ
at u + 2 comes from `returnMask_off_origin_curves`.

## 5. Verification

### 5.1 Builds

The subagent built `MaskArcs` twice with `lake build`, a docstring edit following the first build (exit 0 at
19:51:39; 19:53:06–19:53:08, exit 0), and `SlideFailure` once (19:53:17–19:53:18, exit 0), then ran `lake env lean` on
each final module (19:53:29–19:53:30, 19:53:36–19:53:37, exit 0); no line contained `warning`, `error` or `sorry`. It
ran the repository build (`lake build`) at 20:23:27: exit 0, "Build completed successfully (35 jobs).", no warning or
error; its log names no PlateauSlideFailure module, and the driver builds the new modules explicitly. The accepted
verifier's run (5.5) ends with the same build before PASS (M): its captured output begins and ends with "Build
completed successfully (35 jobs)." (lines 1 and 1181). The pinned toolchain shows in the subagent's `lake env lean
--version` (19:37:15) and in `focused/toolchain.txt`, both "Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit
5045d0056413266e57c625dcd7c365b10e377c52, Release)".

### 5.2 Statements against the contract

The session fixed the propositions before the brief (`targets_fixed.lean`, run 19:32:48–19:32:52, exit 0; B1). Each is
closed verbatim by its theorem, in the subagent's `conform.lean` (generated by script; 19:54:02–19:54:03, exit 0) and
the session's `conform_orch.lean` (20:01:19–20:01:22, exit 0; C1). The session found each printed type equal to the
printed target (lines joined, white space collapsed) and every leading binder explicit, in the groups
`(u v ρ k : Nat) (x : Cell) (s : Side)`, `(u v ρ : Nat)` and `(u v : Nat)` (C2), and the captured signatures equal to
the targets after its stated normalisation, 3 of 3 (C3); where `MaskArcs` is imported the targets print
`Parity.blank`, since its closure holds `TurmiteLean.Highways.blank` (C5). W11 pins the signatures to
`scripts/plateau_slide_failure/expected_theorem_statements.txt`.

### 5.3 The focused driver

`KernelAudit.lean` traverses every constant whose defining module's name has the prefix
`TurmiteLean.Highways.PlateauSlideFailure`, prints the transcript, writes the identity stream and declarations table,
and aborts on an axiom-level constant; `TheoremStatements.lean` prints the three signatures; `check_outputs.py` scans
the sources (forbidden tokens; theorems only; no public theorem but the three; no attribute) and checks the outputs
(W1–W11); `expected_theorem_statements.txt` holds the pinned signatures; `verify_plateau_slide_failure.sh` runs it all
into a fresh destination. The run of record (`focused/`): 20:59:39–20:59:46, exit 0, last line
`verify_plateau_slide_failure: PASS`. Its inventory: 18 theorems — 3 public, 3 private helpers, 12 generated
auxiliaries; MaskArcs 11, SlideFailure 7; only the three foundations; the kernel identities are in
`focused/plateau_slide_failure_kernel_identities.txt`:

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

The subagent's controls (tampered copies, scratch only) ran in three rounds of 31, 45 and 49 invocations, each control
as required. The session's first sample (16 cases) of the first checker, which implemented the session's
specification as written, found it too loose: an extra public record `<target>.extra_user` and a text naming another
constant were accepted, and four source-scan cases (E1). These were faults of the session's specification; after two
further phases the session's samples gave 27 of 27 and 32 of 32 as wanted, and the session ran the final checker
itself on the run of record (E2).

### 5.4 The exporter and nanoda check

The session ran it, 20:02:51–20:07:34, on the modules as handed back after Phase 1 (D1): a snapshot of the 185-module
closure (hashes: `nanoda/manifests/snapshot.sha256`, 185 files), a fresh serial build (every exit 0), and from it the
same 18 constants, all safe and all export roots (D2). The pinned lean4export's export (15,198,073 bytes, sha256
`7e6dc905eee05f288bd2c5ae6d5a8dfd766e927ef24d572ab8639a7ae8e54e9a`) holds exactly the closure of the 18 roots and no
axiom but the three; the pinned nanoda printed "Checked 3521 declarations with no errors" (exit 0) on it; the
reviewed comparator printed "Matched 3521 declaration records" (D3). Controls: a valid fixture exit 0, an ill-typed
one 101, a forbidden axiom 1, three mutations each 101 (D4). Roots, inventory and the driver's transcript agree, 18
each; Lake's compiled modules and the fresh build define the same constants with identical types and values (D5).
The tools are the reviewed audit's (D6). Independence: nanoda checks without Lean's kernel, but the session ran it;
it is neither independent of the session nor a third party's.

### 5.5 The accepted verifier

The subagent first established freshness by its own commands (the independent review of the accepted commit records,
as the session's brief cites it, that the verifier's own test can be blind when an I/O error hides the destination):
`ls -la` reported "No such file or directory"; the only name in `docs/` with the stem was the record; `git ls-files`
matched nothing. The run (`EVIDENCE=docs/m2_plateau_mask_arcs_slide_failure_evidence sh scripts/verify_parity.sh`,
under `nice -n 19`): 20:54:04–20:57:48, exit 0, last line `verify_parity: PASS`, 1,182 lines, none with `warning` or
`error`. The fourteen outputs are byte-identical to those of `docs/m2_independent_inventory_case_mode_fallback_evidence/`,
in the working tree and as committed (the subagent: 14 of 14 each way; the session: 14 of 14 each way, F1); the run
output equals its `verify_parity_output.txt` byte for byte. The independent inventory check is line 1166:

```text
Independent kernel inventory: 96 plateau terminal-sliding declarations; the delivered identity stream and transcript are the ones this environment requires.
```

It is printed by `KernelReference.lean`, which `scripts/verify_parity.sh` runs at line 372: after the
terminal-sliding audit, before the terminal-sliding signatures and the final checks, and before PASS (line 1182).
Outside the destination the run rewrote six `scripts/*/TheoremStatements.lean` with unchanged bytes and wrote nothing
under `.lake` (F2); `git diff --name-only efe781ad -- scripts` stayed empty: verifier and drivers are the accepted
commit's.

## 6. Preservation

The session's three baseline lists (A3: 8,136 tracked files; 7,452 tracked files of 108 evidence and archive
directories under `docs`, including the previous milestone's `docs/m2_independent_inventory_case_mode_fallback_evidence/`
with 451 of them, O; the author's 1,514 untracked files) were unchanged at every state check (G); the subagent's
`shasum -a 256 -c` found 8,136 of 8,136 tracked files OK in Phases 2, 2b, 2c and 3, and 1,514 of 1,514 untracked in
Phase 3. `git diff --stat` stayed empty: no existing Lean source, statement, script, toolchain or dependency file
changed; since the list covers every tracked file, the frozen M6 files and earlier reports and evidence are among
those found unchanged. New: the record, the two modules, the five driver files, the evidence folder, this report. The
comparison of the commit's tree with the parent's (blob identity of every inherited path) can only follow the commit:
it is the session's check after the commit, reported to the author, and cannot be in this report. The last recheck
of the author's untracked digest before the commit is in `orchestrator_checks/check_before_final_placement_output.txt`.

The commission's "Keep Turmites and vant-hunts read-only.": the subagent's tool calls read and wrote nothing in either
tree; the session's script audits count no Bash command of the subagent naming either tree in any of its phases 1 to
4 (N), and its command check counts none of its own naming either as a path in shell code (N). The harness starts
both parties' shells in a folder of the Turmites tree; every command of the subagent began by changing to the
repository (H).

## 7. Limits, failures and unverified claims

(a) The driver audits only the constants of the two new modules; the inherited stages are the accepted verifier's.
Its traversal and checker share one environment and toolchain. Its surface claim rests on a lexical scan, not a
parser: it does not recognise character literals or a command on none of its lists (a constant so declared would still
be audited by defining module and would have to fit W9's shapes). W9 tests name shapes only: a further theorem record
`<target>._proof_1_9` would pass; the count 12 is pinned by D2, not by the driver (E3). W11 pins the driver's own
first capture; the comparison with the targets is the session's (C3). Nothing is said about the mathematics beyond
what the kernel accepted, or about the docstrings.

(b) The nanoda check is the session's own (5.4).

(c) In Phase 1 the harness refused one read-only command of the subagent (a grep of import lines over wildcards under
`TurmiteLean/Highways`, which its brief permitted) with the reason "[Undermining Oversight]". The subagent stopped;
neither party retried it or ran a substitute. Its question, why the conformance output prints `Parity.blank`, was
settled by C2 and C5. Phase 1 steps 4 to 6 were not run by the subagent: the session ran the state check, and the
focused driver replaced the inventory and the scan.

(d) From the subagent's logs, up to the writing of this report: four messages with two tool calls (two in Phase 1,
two in Phase 2b); two commands with repository-relative paths in Phase 1, besides the two stated exceptions of Phase 3
(the session's audit counts a third Phase 3 match, a path in echoed text; H); one tool error (an Edit before a Read,
Phase 2b); one faulty comparison loop in Phase 3, rerun into new files; a compaction notice before Phase 2, after
which it re-read its rules. Later entries are in `subagent/logs/conduct.txt` and `subagent/logs/failures.txt`. The
session's own failures and faults are listed in order in `process/my_failures.txt`.

(e) Neither party re-read the proofs of inherited theorems (kernel-checked through the build and re-checked by nanoda
as dependencies), tested executable behaviour, or checked anything in B5 to B8.

(f) No stage evaluation: the two modules hold no `decide`, `rfl` or `simp`; their twelve `omega` calls (seven, five)
prove index arithmetic; the session's search found no `#eval` or `#reduce` in any of 89 files ending in `.lean` under
both parties' scratch folders, nor in the four new Lean files of the repository, and the tampered module copies of
the controls were scanned as text, never compiled (L); the driver's scan found none of its forbidden tokens. The
session reports no `#eval`, `#reduce` or stage evaluation of its own (K).

## 8. Evidence map

- Commission: `docs/m2_plateau_mask_arcs_slide_failure_instruction_verbatim.md`.
- Modules: `TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean` and `SlideFailure.lean`.
- Driver: `scripts/plateau_slide_failure/` (five files).
- Evidence, `docs/m2_plateau_mask_arcs_slide_failure_evidence/`: the fourteen outputs and `verify_parity_output.txt`;
  `focused/` and `focused_verify_output.txt`; `nanoda/`; `orchestrator_checks/`; `process/`; `subagent/`.
- Commands: the subagent's steps in `subagent/logs/steps_log.txt` and the time lines of
  `process/orchestrator_transcript_audits.txt`. Logs: under `subagent/`, and the two captured run outputs. Manifest:
  `process/inventory.txt` (sha256, size and path of every other file of the folder).
- Re-run from the repository root, each into a NEW destination:
  `EVIDENCE=<new destination> sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh` and
  `EVIDENCE=docs/<milestone>_evidence sh scripts/verify_parity.sh` (the verifier's usage line, its line 21, in the
  session's reading).
