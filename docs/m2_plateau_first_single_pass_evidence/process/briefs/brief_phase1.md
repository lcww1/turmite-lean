# Brief — M2 plateau first single pass in Lean (branch `lean/m2-plateau-first-single-pass-2026-11-27`): Phase 1

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_fsp.txt` (75 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of an
existing Lean source, definition or theorem statement, a change of the default branch, or any network use.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (the only writable project tree; the branch is created; HEAD is
  `6abe849ab7f31281c243b54ba07cc4b7cec383d1`, the commission's starting point; parent
  `52d93f1125c85f27e32f61ad458ce6b32f2f0d89`; `lean-toolchain` is `leanprover/lean4:v4.34.1`).
- `SP` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad`
- `A` = `SP/fsp` (YOUR scratch; empty now). `OPEN` = `SP/fsp_inputs_open` (read-only: this brief; the commission, a
  byte copy of the author's file, sha256 `507eaacb8f0d82bd80a408cf9c4ca068fdfb239727dc6f87c137e0f12bffdfe2`;
  `targets_fixed.lean` with its output `targets_fixed_out.txt`; `lean_files_no_replay.txt`, the 321 tracked Lean
  files outside the closed modules).
- `B` = `SP/baseline_fsp` (read-only hash lists taken before any work: `tracked.sha256` 6,391 files,
  `archives_tracked.sha256` 5,734 files of 102 directories under `docs`, `untracked.sha256` 1,514 files).
- Your shell starts in a folder that the desktop app made under `/Users/liamwelsh/Claude/Turmites/`. Write nothing
  there and read nothing there (rules 1 and 6).

## Rules (each applies from your first tool call; a breach is logged at once in `A/conduct.txt` and reported)
1. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && `. No other `cd` anywhere in a command, not
   in a subshell and not inside a script of yours. Absolute paths everywhere (Read, Write and Edit included).
2. ONE tool call per message. Never two.
3. `python3 -I` only. Your own scripts may read, compare, hash, count, search and write under `A` (and the new files
   this brief names under `REPO`). They start no other process except `lean`/`lake` under rule 9.
4. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean …`, written out in full, no option before `-C`. In this
   phase git is READ-ONLY: status always as
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks status --porcelain`; otherwise only diff, log,
   ls-files, rev-parse, cat-file, show. No add, commit, stash, switch, checkout,
   restore, reset, clean, branch change, config. Never put an e-mail placeholder (`%ae`, `%ce`, `%aE`, `%cE`) or a
   bare `--format=fuller`/`--pretty=fuller` in a git command.
5. NO NETWORK: no ssh, scp, rsync, curl, wget, git fetch/pull/push/clone, no package installs. No remote machine is
   contacted; no source is fetched.
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd,
   git, find, write (the commission: "Leave the Turmites and vant-hunts reference trees untouched."; nothing in this
   milestone needs them).
7. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them. Never give a wildcard or a directory to a content command
   (grep, sed, cat, wc, head, awk, a Python walk) over `TurmiteLean/`, `TurmiteLean/Parity`, `Phase2` or `Phase3`:
   name files one by one, taking names from `OPEN/lean_files_no_replay.txt`. Importing a module whose import chain
   passes through a closed module is fine (Lean loads the compiled file; nobody reads the source).
   `TurmiteLean/Highways/` and its subdirectories may be read with wildcards.
8. Under `REPO/docs` you read exactly these files and nothing else: `m2_plateau_first_contact_report.md` (the
   mathematical specification), `m2_plateau_first_single_pass_instruction_verbatim.md` (the commission's record) and,
   if you need them, `m2_plateau_end_strip_report.md` and `m2_plateau_separation_audit_report.md`. Never list, search
   or walk any other path under `docs/` (the evidence folders of earlier milestones stay unopened), and never build a
   search list from a git filter that can reach `docs/`. `OPEN` and `B` are read-only. Nothing under
   `/Users/liamwelsh/.codex/` or `~/.claude` is read, listed, written or executed by you; no transcript, no task file.
9. Lean and Lake: run them only with the repository as working directory; check `lake env lean --version` once and
   log it (expected: version 4.34.1). No toolchain or dependency change, no `lake update`, no `lake clean`, no
   `elan` command. ONE build or checker process at a time, ALWAYS as `nice -n 19 …`; never start a second while one
   runs. Use the Bash tool's timeout (up to 600000 ms); if a build needs longer, run it in the background and wait
   for its completion notice — no polling loops, no parallel work that compiles. In this phase you do NOT run
   `scripts/verify_parity.sh`, an exporter or nanoda.
10. The commission's exclusions, to the letter. No `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`,
    `implemented_by`. No `#eval` or `#reduce` anywhere. All reasoning symbolic: no new module, probe, control or
    scratch calculation constructs or evaluates a concrete stage — no `decide`, `rfl`, `simp`, `omega` or `norm_num`
    whose goal evaluates a lap, a field `lapIter n …`, a visited set `visitedIter n …`, a visit count, a history
    label, a return time, a tour index, `firstReturn`, `lastReturn` or an area at a concrete numeral index or time.
    Allowed: symbolic induction; arithmetic; finite case tables over symbols, parities and rotors (as the existing
    `revert a; decide` lemmas of `Parity/Symbols.lean` do); the three cases of `visitCount_cases`; offsets added to
    the VARIABLE indices i and j; definitional unfolding of a recursion at a variable index. No simulation, replay
    experiment, Golly run, trajectory enumeration, benchmark or empirical measurement. Nothing of Addendum 4.
11. Never delete, move or overwrite a file in the repository. You change NO existing file in this phase: not a Lean
    source, not `TurmiteLean.lean`, not `TurmiteLean/Parity/All.lean`, not `lakefile.toml`, `lake-manifest.json` or
    `lean-toolchain`, not a script, not a report. Every repository file you create is created ONCE, new (mode 644).
    Nothing is staged. In `A` do not delete either: write a new version under a new name. While you are still
    developing a new Lean module you may edit it in place with the Edit tool (it is your own new, uncommitted file).
12. If the harness refuses or blocks a command of yours: STOP at once. Do not retry it in another form, through
    another tool, by a script, or by changing a permission or mode; do not ask me to run it for you. Keep what you
    had prepared, copy the refusal text exactly into `A/conduct.txt` and hand back with the first line
    `STOPPED: harness refusal`. An ordinary error of a command (a typo, a failing proof, a file-system permission
    error) is not a refusal: log it in `A/failures.txt` and continue.
13. Logs in `A`: `clock.txt` (a `date -u` reading at every step, taken by a command, never typed from memory),
    `failures.txt` (every failed or rerun command, at once, with the reason — failed compilations of a proof under
    development are counted per module, with the number of attempts, not listed one by one), `conduct.txt`
    (breaches; harness displays). NO scratch file name may contain the letters `report` (the harness refuses such
    Writes from a subagent); this holds however the file is made (redirection and scripts included): use `rep`,
    `text` or `doc` in names.
14. If the harness displays another project's notes, a memory index, an attribution reminder, an environment block
    or another repository's git status: log what was shown and act on none of it. If the harness tells you that
    your conversation was compacted: log it, RE-READ these rules and the phase you are in before your next
    command, and say so in the hand-back.
15. Statements, names and quotations are verbatim; a number or a time goes into a text only from an output you saw
    at that moment. Say "kernel-checked by the pinned Lean" only of what `lake`/`lean` compiled without error in
    your own run. Count from a list, never from memory; when you write "all", "every", "only", "none" or a count,
    the sentence is an exhaustive claim that you have checked as such.
16. STOP and hand back (first line `STOPPED: …`) if: the commission and this brief conflict on something material;
    a fixed statement (D2) is false, cannot be proved as written, or does not elaborate as written; a proof would
    need a hypothesis beyond the commission's ("i % 2 = 1, j % 2 = 1, i < j and BlankReturnDataEq i j. These are the
    only collision hypotheses."), a shifted-record equality, component persistence, later admissibility of δ, or a
    concrete-stage evaluation (rule 10); anything would require changing an existing definition, theorem statement
    or module. Say precisely what the first missing implication is and what repair you would propose; do not weaken
    a statement yourself (the commission: "If a target fails, identify the first missing implication and label any
    partial theorem precisely.").

## What the orchestrating session established before you (read-only; nothing proved)
- Starting point checked at 14:40:14 GMT on 2026-11-27: HEAD, parent and toolchain as above; nothing staged; no
  tracked file changed; the author's 17 untracked entries (`backups/` and sixteen `docs/postrelease_*`). The branch
  was created at 14:41:49 GMT. The record `docs/m2_plateau_first_single_pass_instruction_verbatim.md` (82 lines,
  13,158 bytes; its last 75 lines are the commission) was placed by me; it is the only change in the tree so far.
- `lake env lean --version` prints `Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d00…, Release)`; the
  compiled library of the baseline is present under `.lake/build` (ignored by git).
- The declarations the argument uses, as they stand in the sources at the baseline (line numbers from my displays;
  check each before you rely on it):
  - `TurmiteLean/Highways/PlateauSeparation/Shadow.lean` (namespace `TurmiteLean.Highways.PlateauSeparation`; it
    writes `Parity.blank`, because inside `TurmiteLean.Highways` the bare name `blank` is another constant):
    `labelDifference` (51), `returnMask` (55), `field_eq_toggle` (66), `returnMask_visitCount_zero` (73),
    `returnMask_visitCount_one_zero` (78), `returnMask_visitCount_two_zero` (93), `field_shadow_step` (128),
    `visited_shadow_step` (168). `…/PlateauSeparation/EndStrip.lean`: `lastReturn_even` (67), `collision_margin_odd`
    (130).
  - `TurmiteLean/Highways/Plateau/Geometry.lean` (namespace `TurmiteLean.Highways.Plateau`): `firstReturn` (55),
    `lastReturn` (57), `footprint` (60), `plateau_correspondence` (258), `odd_collision_same_plateau` (383).
  - `TurmiteLean/Parity/Symbols.lean`: `parity` (31), `rotorOf` (34), `increment` (43), `parity_add` (45),
    `add_increment_zero` (48), `parity_increment_one` (51), `parity_increment_two` (52), `rotorOf_add_two` (54),
    `rotorOf_add_one` (58), `switchRotor_ne` (63). `TurmiteLean/Parity/Lap.lean`: `OnGamma` (27), `gammaParity`
    (63), `visitCount` (70), `visitCount_cases` (79), `lapSymbols` (84), `lapVisited` (88), `lapLabels` (102),
    `gammaParity_of` (105), `gammaParity_of_not` (107). `TurmiteLean/Parity/ComponentToggle.lean`: `flip0` (62),
    `rotorOf_flip0` (65), `parity_flip0` (69), `toggleOn` (81), `toggleOn_of` (84), `toggleOn_of_not` (87),
    `rotorOf_toggleOn` (91), `parity_toggleOn` (98), `tiling_toggleOn` (105), `onGamma_toggleOn` (217),
    `visitCount_toggleOn` (229), `lapSymbols_toggleOn` (240). `TurmiteLean/Parity/Realisation.lean`: `H1` (36),
    `Certificate.h1` (213). `TurmiteLean/Parity/Returns.lean`: `blank` (44), `blank_blockAligned` (46),
    `emptyVisited` (51), `lapIter_succ'` (112), `visitedIter_succ'` (117), `stageCertificate` (174), `stageH1` (179).
    `TurmiteLean/Parity/Transport.lean`: `lapIter` (57), `visitedIter` (61), `originIter` (73), `natParity` (78),
    `originIter_eq` (87). `TurmiteLean/Parity/Propagation.lean`: `parity_add_zero` (28), `parity_double` (30),
    `Certificate.gamma_label` (37). `TurmiteLean/Parity/ContactParity.lean`: `stageCertificate_succ_τ` (126).
    `TurmiteLean/Parity/History.lean`: `stageCertificate_eq_history` (109). `TurmiteLean/Parity/DecisionDomains.lean`:
    `originIter_odd` (259), `historyParity` (269). `TurmiteLean/Parity/AdmissibleChange.lean`:
    `parity_ne_iff_add_eq_one` (48), `changeMask` (78), `changeMask_iff` (89).
    `TurmiteLean/Parity/ReturnSeparation.lean`: `blank_stage_field_injective` (61).
    `TurmiteLean/Parity/ReturnDataBridge.lean`: `BlankReturnDataEq` (57), `blankReturnDataEq_iff` (64).
- `OPEN/targets_fixed.lean` states every target of D2 as a proposition under `#check`, after two reference
  definitions. I ran it once (`lake env lean`, 14:47:37–14:47:41 GMT, exit 0, no error, no warning, output
  `OPEN/targets_fixed_out.txt`, 30 propositions): every statement ELABORATES against the baseline. Nothing in it is
  proved.
- The verifier `scripts/verify_parity.sh` (293 lines) has four stages (Parity; `TurmiteLean/Highways/*.lean`, not
  recursive; `TurmiteLean/Highways/Plateau/*.lean`; `TurmiteLean/Highways/PlateauSeparation/*.lean`). A sibling
  directory `TurmiteLean/Highways/PlateauFirstContact/` is seen by none of them (the commission: "so the existing
  end-strip statement generator continues to see exactly its original modules"); the new modules get their own audit
  scripts in a later phase.

## Design decisions (mine; if your analysis shows one is wrong, say so with evidence — do not deviate silently)
**D1 Destination.** A new directory `REPO/TurmiteLean/Highways/PlateauFirstContact/` with exactly four modules, all in
namespace `TurmiteLean.Highways.PlateauFirstContact` (EVERY new declaration, helpers and the generic laws included,
lives in this namespace, so that the later audit by defining module can recognise it):
- `LocalLaws.lean`: L1–L3, for an arbitrary `SymbolField` and cell predicate. It imports existing Parity modules only
  (`TurmiteLean.Parity.ComponentToggle` and what `H1` needs), no Highways module, and uses no stage certificate (the
  commission: "Neither law requires stage certificates.").
- `Contact.lean`: the two definitions and C1–C7. Imports `LocalLaws`,
  `TurmiteLean.Highways.PlateauSeparation.Shadow` and the Parity module(s) it needs (`ReturnSeparation` for
  `blank_stage_field_injective`). No plateau geometry. The contact is chosen here, from the lower segment alone,
  BEFORE any claim about later pairs of fields (commission section 3).
- `StoppedShadow.lean`: S1–S11. Imports `Contact` and the Parity modules it needs. No plateau geometry.
- `Bounds.lean`: B1–B9. Imports `StoppedShadow` and `TurmiteLean.Highways.PlateauSeparation.EndStrip` (which brings
  `Plateau.Geometry` and `lastReturn_even`).
Add another existing module to an import list only if a proof needs it; say which and why. `TurmiteLean.lean`,
`TurmiteLean/Parity/All.lean`, every existing module, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` stay
unchanged; no aggregator module (the later audit will build the root
`TurmiteLean.Highways.PlateauFirstContact.Bounds`).

**D2 The fixed statements.** `OPEN/targets_fixed.lean` is the specification. Copy the two definitions into
`Contact.lean` EXACTLY as written there (add docstrings), and prove every `#check`ed proposition as a theorem under
the name below, with the proposition's hypotheses as arguments in the same order (so that `@name` has exactly the
checked proposition as its type, up to binder names). Write `Parity.blank` where the file does. In the order of the
file:

| # | name | module | commission |
|---|---|---|---|
| Def1 | `SinglePass` (definition) | Contact | notation S_k(x) of §1 |
| Def2 | `FirstSinglePass` (definition) | Contact | §3 "the least k with ∃ x, S_k(x)" |
| L1 | `lapSymbols_toggleOn_iff` | LocalLaws | §2 first law (equality of fields) |
| L2 | `rotorOf_lapSymbols_toggleOn_ne_iff` | LocalLaws | §2 second law, pointwise at every cell |
| L3 | `no_double_pass_of_H1` | LocalLaws | §2 the H1 lemma |
| C1 | `returnMask_nonempty` | Contact | §3 ∃ x, M x |
| C2 | `mask_cell_single_pass` | Contact | §3 a single pass in the laps [i, j), for EVERY mask cell |
| C3 | `single_pass_in_interval` | Contact | §3 the interval witness |
| C4 | `firstSinglePass_exists` | Contact | §3 existence of the least offset, with i + τ < j |
| C5 | `firstSinglePass_unique` | Contact | the least offset is unique (so every clause speaks of the same τ) |
| C6 | `firstSinglePass_lt` | Contact | §3/§4 i + τ < j |
| C7 | `firstSinglePass_three_le` | Contact | §3/§4 3 ≤ τ |
| S1 | `zero_below` | StoppedShadow | §4 clause 2 |
| S2 | `field_shadow_upto` | StoppedShadow | §4 clause 4, k ≤ τ |
| S3 | `visitCount_shadow_upto` | StoppedShadow | §4 clause 5, k ≤ τ |
| S4 | `visited_shadow_upto` | StoppedShadow | §4 clause 6, k ≤ τ + 1 |
| S5 | `mask_not_double_at` | StoppedShadow | §4 "the positive-count mask cells are exactly S_τ" (no count 2) |
| S6 | `mask_positive_iff_singlePass` | StoppedShadow | §4 τ is also the first geometric contact |
| S7 | `rotor_break` | StoppedShadow | §4 clause 8 |
| S8 | `no_toggle_after` | StoppedShadow | §4 "rules out even a different low-bit toggle mask at that endpoint" |
| S9 | `label_shadow_upto` | StoppedShadow | §4 clause 7, k ≤ τ + 1 |
| S10 | `labelDifference_shift` | StoppedShadow | §4 "Equivalently, labelDifference (i+k) (j+k) = labelDifference i j" |
| S11 | `first_single_pass_shadow` | StoppedShadow | §4 THE theorem: hypotheses and conclusions of the report's §8 |
| B1 | `labelDifference_zero_on_gamma` | Bounds | §5 δ = 0 on the common origin curve, k ≤ τ |
| B2 | `gap_bound` | Bounds | §5 i + τ + 2 ≤ j |
| B3 | `gap_bound_parity` | Bounds | §5 i + τ + 2 + e ≤ j, e = τ % 2 |
| B4 | `gap_six` | Bounds | §5 recover i + 6 ≤ j |
| B5 | `margin_bound` | Bounds | §5 j + τ + 1 ≤ lastReturn m |
| B6 | `margin_bound_parity` | Bounds | §5 j + τ + 1 + e ≤ lastReturn m |
| B7 | `margin_five` | Bounds | §5 recover j + 5 ≤ lastReturn m |
| B8 | `contact_bounds_exists` | Bounds | §5 the common positive rank derived, both memberships, both bounds |
| B9 | `first_single_pass_contact` | Bounds | §4 "usable together": every clause and both bounds for ONE τ |

Notes on the specification (mine; check them, and tell me if one is wrong):
- **Where the fixed statements differ from the commission's wording** (I will report these to the author as such):
  (a) the two definitions `SinglePass` and `FirstSinglePass` are new names for the commission's S_k(x) and its least
  k; the commission says "Use the existing definitions", so S11 and B9 are stated in unfolded form, word for word
  as the report's §8, and the definitions serve only to attach the other clauses "to the very same least witness";
  (b) the order hypothesis `i < j` appears only where a proof needs it (C1–C4, C6, S11, B2–B9): C7, S1–S10 and B1
  are stated without it, which is stronger than commissioned, because an unused hypothesis would be a linter warning
  (C5 has no collision hypothesis at all); if one of these does need `i < j`, STOP and tell me — do not add it
  yourself; (c) C2 says more than "a single pass in the laps [i,j)": it gives one for every mask cell; (d) S5, S6,
  S8 and S10 are not listed as clauses in the commission: they state remarks of its section 4 as theorems; C5
  (uniqueness of the least offset) and B9 (every clause and both bounds for one τ) are mine, to make the clauses
  usable together; (e) B5–B7 take an arbitrary positive rank
  `m` with `firstReturn m ≤ i` and `j ≤ lastReturn m` (the form of `collision_margin`), and B8 derives such a rank
  from `odd_collision_same_plateau`, as the commission asks.
- S11 is the report's §8 statement, lines 103–112 of `docs/m2_plateau_first_contact_report.md`; write it with the
  binders of that text (`(i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j) (h : BlankReturnDataEq i j)`).
  Prove it FROM the clause theorems for a `τ` with `FirstSinglePass i j τ` (C4, C7, S1, S2, S4, S7), so that it is
  about the same least witness; likewise B9.
- Follow the commission's proof routes (its sections 2–5) step by step; they are requirements, not suggestions:
  L1/L2 by `visitCount_toggleOn` and the 0, 1 and 2 cases of the visit count ("A double pass commutes with the
  low-bit toggle"); L3 by parity ("A double pass would force both symbols to have parity zero at x, whereas the
  toggle reverses parity there"); C1 from `field_eq_toggle` and `blank_stage_field_injective`; C2 by an interval
  induction on the symbol update ("An interval induction showing parity would be constant in the absence of single
  passes suffices"); τ least, chosen from the lower segment alone; 3 ≤ τ from the three inherited zero-count lemmas;
  the shadow induction starting with `field_eq_toggle`, with both H1 proofs from `stageH1` and the field relation at
  the offset in hand, minimality excluding count 1, `field_shadow_step` for the next field relation; the rotor law
  applied at the lap τ; `visitCount_toggleOn` and `visited_shadow_step` for the extra visited-set offset; the labels
  through `stageCertificate_eq_history`, `stageCertificate_succ_τ` and `lapLabels` ("both label updates add the same
  gammaParity at every half-edge"); B2 from a half-edge p with δ p = 1 and B1 ("This argument needs no
  component-persistence theorem"); B5 by q = lastReturn m + 1 − j, the visited-set relation at q and
  `plateau_correspondence` in the converse direction ("Supply the positive rank, positive indices and endpoint
  arithmetic explicitly"); the parity forms from i, j odd and `lastReturn_even`. Where you depart from a route, say
  where and why.
- The least-element step: the lake manifest lists NO package, so nothing outside the pinned core exists. Do not
  assume a library function such as `Nat.find`; prove the step by strong induction (or use what the pinned core
  really provides, after checking that it does), and say which.
- The offsets are exact and must stay exact: field relation and equal visit counts for k ≤ τ; visited sets and
  labels for k ≤ τ + 1; the rotor statement at τ + 1 only. NO field relation at τ + 1 is stated — S8 says there is
  none of that form. Nothing is claimed beyond τ + 1.
- Out of scope, do not prove or state (the commission: "Defer shifted-record classification, support-component
  persistence and terminal sliding."): equality or inequality of the data of shifted pairs; persistence of the
  components of the support of δ; one-sided attachment; mirror symmetry of the contact; the terminal normal form;
  later admissibility of δ ("Later admissibility of δ would require a separate argument"); any statement that a
  collision exists or does not exist; determination. A shifted discrepancy gives no contradiction to the original
  data equality, and no module text may suggest that it does.
- Helper lemmas are allowed (private or public; report every one with its statement). No helper hypothesis may go
  beyond rule 16's list.

**D3 Documentation in the modules.** Each module opens with a docstring that says: new in the M2 plateau
first-single-pass milestone of 2026-11-27; it changes no existing module, definition or theorem statement; what it
proves, with the exact offset ranges; what it inherits (name the declarations); what stays open (whether any
collision exists; determination on R) and what is deferred (the list above). `StoppedShadow.lean` says that every
theorem there is CONDITIONAL on a collision, that the first contact is forced, not forbidden, and that the rotor
difference at τ + 1 concerns the shifted pair and contradicts nothing about the original pair. Every public theorem
has a docstring in plain words. End each module with `#print axioms` lines for its public declarations (as the
PlateauSeparation modules do). Docstrings and comments must not contain the words `sorry`, `admit`, `axiom`
(singular), `native_decide`, `unsafe` or `implemented_by`, nor `#eval` or `#reduce`: the verifier's source scan
rejects them wherever they stand.

## Phase 1 — the four modules (the only repository change: four new files in one new directory)
0. Preflight, read-only: HEAD, branch, `git -C … --no-optional-locks status --porcelain` (expected 18 lines: the
   author's 17 untracked entries and `?? docs/m2_plateau_first_single_pass_instruction_verbatim.md`), nothing staged;
   confirm `A` is empty; `lake env lean --version`. Log the clock.
1. Read the commission and `OPEN/*` in full; read `docs/m2_plateau_first_contact_report.md` §§1–4 and 8 (the
   specification: "Its first-contact results are paper deductions"); read the modules and statements you need (named
   files only for `TurmiteLean/Parity`; rule 7). Read the actual theorem statements and the directly needed proofs;
   do not rely on the summaries in the reports or in this brief where a repository declaration exists.
2. Create `LocalLaws.lean`, `Contact.lean`, `StoppedShadow.lean`, `Bounds.lean` under
   `REPO/TurmiteLean/Highways/PlateauFirstContact/` and prove D2. Compile one process at a time:
   `nice -n 19 lake build TurmiteLean.Highways.PlateauFirstContact.LocalLaws`, then `…Contact`, `…StoppedShadow`,
   `…Bounds`; keep the final successful output of each in `A/build_<Module>.txt`. Then compile each final module
   explicitly, one at a time: `nice -n 19 lake env lean TurmiteLean/Highways/PlateauFirstContact/<Module>.lean`,
   output in `A/lean_<Module>.txt`. Record every warning verbatim; the final modules compile without warnings. No
   `set_option` that silences a linter.
3. Conformance, by your own run: `A/conform.lean` imports the root (`…PlateauFirstContact.Bounds`) and contains, for
   every row L1–B9 of D2, `example : <the proposition exactly as in OPEN/targets_fixed.lean> := @<name>` (inside the
   namespace, with the same `open`s), two `rfl` examples that the definitions are the reference forms, plus
   `#check @<name>` and `#print axioms <name>` for every public declaration of the four modules (definitions and
   helpers included). Run `nice -n 19 lake env lean A/conform.lean > A/conform_out.txt`. Allowed: `propext`,
   `Classical.choice`, `Quot.sound` only.
4. Inventory by defining module, by your own run: `A/inventory.lean` imports the root and lists, sorted, every
   constant of the environment whose DEFINING MODULE is one of the four new modules (private and generated auxiliary
   constants included), each with its kind (theorem, definition, …) and its module — the technique of
   `scripts/plateau_separation/KernelAudit.lean`, which you may read. Output `A/inventory_out.txt`. Report the total,
   the count per module, and EVERY constant whose name does not begin with
   `TurmiteLean.Highways.PlateauFirstContact.` (for instance an equation lemma that Lean generated on demand for a
   library definition): the later audit must know them.
5. Scans by script → `A/scan.txt`: the four modules contain none of the words of D3's last sentence and no
   `set_option`; list every `decide`, `rfl`, `simp`, `omega` call whose goal mentions a numeral index of `lapIter`,
   `visitedIter`, `visitCount`, `historyParity`, `firstReturn` or `lastReturn` — there should be none beyond offsets
   added to variables — each with its line and what it proves.
6. State check, read-only: `git -C … --no-optional-locks status --porcelain` (the new
   `TurmiteLean/Highways/PlateauFirstContact/` directory as untracked, the verbatim record, the author's 17 entries;
   nothing else), `git -C … diff --stat` (empty: no tracked file changed), nothing staged.

## Later phases (do NOT start them; each needs my go-ahead)
An audit stage for the four modules (fresh scripts under `scripts/plateau_first_contact/`), ONE run of record of the
repository verification into a fresh evidence destination with the nine inherited outputs compared byte for byte
against `docs/m2_plateau_end_strip_evidence/`, the correspondence table and the report. The focused exporter and
nanoda check from an isolated final-source snapshot is run by the session; you run no build while it runs. Then the
documents, read adversarially by the other party on scratch copies before anything is placed — MATERIAL findings
stop a placement, WORDING findings are recorded and reported — final checks and ONE local commit of explicit paths.

## Hand-back 1 (through your final message; concise)
First line `PHASE 1 COMPLETE: four modules compiled; nothing staged` or `STOPPED: …`. Then, each on its own: the
modules (lines, bytes, sha256); what compiled, with times and every warning; conformance (how many `example`s, all
accepted or which not); the axioms found; the inventory (total, per module, every constant outside the namespace);
every helper lemma with its statement; each import list; where a proof departs from the commission's route; how the
least-element step is proved; every use listed by the scan of step 5; any target not achieved exactly as fixed, with
the first missing implication; any design objection; anything in the commission that this brief gets wrong; every
failure, rerun, breach and harness display with its clock reading; what you did NOT do.
