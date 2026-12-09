# Brief — M2: first-contact visit counts and sharing at v = u + ρ + 3 (branch `lean/m2-first-contact-visit-count-shortest-gap-sharing-2026-12-09`): Phase 1 (the two Lean modules)

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_fcv.txt` (41 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of an
existing Lean source, definition or theorem statement, a change of a verifier or of one of its drivers, a change of
the default branch, or any network use.

The commission asks for Lean theorems in two groups (its section 1: the visit-count law of a first-contact cell and
two short-gap consequences; its section 2: the sharing equivalence at v = u + ρ + 3 with its complementary statement
and the exclusive alternatives), their verification, one report and one additions-only local commit. THIS PHASE IS
THE TWO LEAN MODULES ONLY: the count module first, then the shortest-gap module, which applies the count module. Do
not draft the report now, and write no driver.

The commission's second paragraph reports an independent review (it "accepts the pairwise visit criterion and the shortest strict-gap classification in docs/m2_larger_gap_first_contact_shared_curve_audit.md as paper deductions"
and "found a further constraint at line 92 from stageH1"). Neither of us has that review's text: we have these sentences. A
paper deduction is not a kernel check; every target below is to be PROVED here. The commission also says:
"The full strict-gap question stays open." Nothing in this milestone
claims otherwise.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (the only writable project tree; the branch is created; HEAD is
  `91357a8bafa38c51d3ad9a3112c0713e6395fc02`, the commission's baseline; its one parent is
  `45687bc3426a63e9bbf700f2364a5ff0c5381ea6`; `lean-toolchain` is `leanprover/lean4:v4.34.1`).
- `SP` = `/private/tmp/claude-501/s/287161708042/scratchpad`
- `A` = `SP/fcv` (YOUR scratch; it does not exist yet: create it, and `A/private` in it). `OPEN` =
  `SP/fcv_inputs_open` (read-only: this brief; `commission_fcv.txt`, the author's 41 lines extracted by script from
  the session record, sha256 `4fe85fa9abff40ca650d688c0c2a363a4c013f929a953d8eefddc1030e887141`; `targets_fixed.lean`
  (130 lines) with its output `targets_fixed_out.txt` (124 lines); `lean_files_no_replay.txt`, the 335 tracked Lean
  files of the library outside the six closed modules: the root `TurmiteLean.lean` and 334 files under
  `TurmiteLean/`).
- `B` = `SP/baseline_fcv` (read-only hash lists taken before any work). In this phase you use ONE of its files:
  `tracked.sha256` (10,510 files). You do not open its other files.
- Every other folder under `SP` is mine: do not list, read or write there (`SP/review_fcv`, the folders of earlier
  milestones). Your texts are to be written from the sources, not from my notes.
- Your shell starts in a folder that the desktop app made under `/Users/liamwelsh/Claude/Turmites/`. Write nothing
  there and read nothing there (rules 1 and 6).
- PRIVATE: the names of the author's untracked files. Never copy a status line of an untracked entry of the author
  into a log, a text or a hand-back. Every `status` output goes into a file under `A/private/` (which will never be
  placed anywhere); your log gets counts, and a listing only of the milestone's own paths (rule 4).

## Rules (each applies from your first tool call; a breach is logged at once in `A/conduct.txt` and reported)
1. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && `. No other `cd` anywhere in a command, not
   in a subshell, not inside `$(...)`, not as a no-op, not inside a script of yours. Absolute paths everywhere (Read,
   Write and Edit included; also inside commands and inside the log text a command appends: write
   `/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/...`, never `TurmiteLean/...`, in anything a command touches —
   the ONE exception is a Lean module NAME given to `lake build`). In zsh never name a shell variable `path`, and
   write `${VAR}` before a colon.
2. ONE tool call per message. Never two — not for Reads, not for Edits of your own files. Count before you send. (In
   earlier milestones subagents broke this rule, each time harmlessly and each time found by my script audit of the
   record; it broke most often right after a context compaction.)
3. `python3 -I` only. Your own scripts may read, compare, hash, count, search and write under `A` (and the two new
   files this brief names under `REPO`). They start no other process. They do TEXT processing only: no script of
   yours computes a lap, a stage, a walk, a footprint, a tiling, a curve, a visit count or any other object of the
   turmite.
4. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean ...`, written out in full (never by another path to the
   git program), with `--no-optional-locks` directly after the repository path for `status` and every `diff`. Git is
   READ-ONLY in this phase and in every later phase except the two writing commands that the commit phase will name:
   `status --porcelain`, `diff`, `diff-tree`, `log`, `ls-files`, `ls-tree -r`, `rev-parse`, `rev-list`, `cat-file`,
   `show`, `hash-object` WITHOUT `-w`, `branch --show-current`, `branch -r --contains`. No add, commit, stash,
   switch, checkout, restore, reset, clean, branch change, config, tag, check-ignore, write-tree, worktree. Never an
   e-mail placeholder (`%ae`, `%ce`, `%aE`, `%cE`) or a bare `--format=fuller`. Pathspecs given to git are absolute
   paths too. The status is taken as
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks status --porcelain > A/private/<name>.txt` (with
   `A` written out); you then log its line count and display ONLY the lines that match `TurmiteLean/`, `scripts/`
   or `m2_first_contact_visit` (a `/usr/bin/grep -E` over that file).
5. NO NETWORK: no ssh, scp, rsync, curl, wget, git fetch/pull/push/clone, no package installs, no toolchain download.
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd,
   git, find, write (the commission: "Keep Turmites and vant-hunts read-only.";
   nothing in this milestone needs them). `REPO/AGENTS.md` names three manuscripts in those trees as mathematical
   references: this milestone's specification is in `REPO` (rule 8), so you do not open them.
7. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them. NEVER a wildcard or a directory in any content command
   (grep, sed, cat, wc, head, awk, a Python walk) over `TurmiteLean/` or one of its folders: name files one by one,
   taking names from `OPEN/lean_files_no_replay.txt`. Read an inherited Lean file with the Read tool; a search is a
   `/usr/bin/grep -n` over ONE named file per command. Importing a module whose import chain passes through a closed
   module is fine (Lean loads the compiled file; nobody reads the source).
8. In `REPO` outside the Lean sources you read IN THIS PHASE exactly these files, each by its full name, with no
   listing or search of any folder: `AGENTS.md` (99 lines, in full, step 1; the commission:
   "Read AGENTS.md."); under `docs`:
   `m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md` (the commission's record, 52 lines);
   `m2_larger_gap_first_contact_shared_curve_audit.md` (124 lines; the paper audit whose deductions this milestone
   formalises: its section 6, lines 84 to 99, holds the count law, the v = r + 3 equivalence and line 92). Under
   `scripts`: `plateau_south_support_side/KernelAudit.lean` (82 lines; the inventory technique, step 6) and
   `plateau_south_support_side/check_outputs.py` (527 lines; its header and its token lists, which a later source
   scan of your modules will apply). Nothing inside any `REPO/docs/*_evidence` folder or any other folder under
   `REPO/docs` is opened, listed or searched, and no search list is built from a git filter that can reach `docs/`.
   All these files are FROZEN: read, never changed. Nothing under `/Users/liamwelsh/.codex/` or `~/.claude` is read,
   listed, written or executed by you; nothing under the harness's `tasks/` or `tool-results/` folders is opened.
9. Lean and Lake: run them only with the repository as working directory; check `lake env lean --version` once and
   log it (expected: version 4.34.1). No toolchain or dependency change, no `lake update`, no `lake clean`, no
   `elan` command. ONE build or checker process at a time, ALWAYS as `nice -n 19 ...`; never start a second while
   one runs. A run that may take longer than about two minutes is started with the Bash tool's BACKGROUND option,
   its output redirected by the command itself into a file under `A`, with a line holding the exit status and
   `date -u` written by the same command line when it ends; between such a launch and the harness's completion
   notice: NO Bash command at all (text work with Write, Edit and Read on your own files is allowed). In this phase
   you run ONLY: `lake env lean --version`,
   `lake build TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount`,
   `lake build TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap`, `lake env lean <one file>` and, once
   at the end, the repository build `lake build`. You do NOT run `scripts/verify_parity.sh`, another verifier
   script, an exporter or nanoda.
10. The commission's exclusions, to the letter. No `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`,
    `implemented_by` (the commission: "Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts.").
    "No stage evaluation anywhere, including scratch, #eval or #reduce. No empirical runs, trajectory replay, simulation, Golly, M5 work or Addendum 4." So: no `#eval`, no `#reduce`, scratch probes
    included; all reasoning symbolic, at the VARIABLE return indices u, v, ρ. No module, probe or scratch
    calculation constructs or evaluates a concrete stage — no `decide`, `rfl`, `simp`, `omega` or `norm_num` whose
    goal evaluates a lap, a field `lapIter n ...`, a visit count, a history label, a counter, a return time, a walk,
    a footprint, a tiling or a curve at a concrete numeral index or time. Allowed: symbolic induction; arithmetic on
    indices, offsets, times, sums of visit counts and cell coordinates; finite case tables over symbols, parities,
    rotors, tiles and sides (as the existing `revert a; decide` and `cases t <;> cases s <;> decide` lemmas do);
    offsets added to the variable indices; definitional unfolding of a definition at a variable index.
11. Never delete, move or overwrite a file in the repository. You change NO existing file in this phase: not a Lean
    source, not `TurmiteLean.lean`, not `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`, not a script, not
    a report, not the record. The TWO repository files you create are each created ONCE, new (mode 644). Nothing is
    staged. In `A` do not delete either: a result gets a new name. While you are still developing a new Lean module
    you may edit it in place with the Edit tool (it is your own new, uncommitted file).
12. If the harness refuses or blocks a command of yours: STOP at once. Do not retry it in another form, through
    another tool, by a script, or by changing a permission or mode; do not ask me to run it for you. Keep what you
    had prepared, copy the refusal text exactly into `A/conduct.txt` and hand back with the first line
    `STOPPED: harness refusal`. An ordinary error of a command (a typo, a failing proof, a file-system permission
    error) is not a refusal: log it in `A/failures.txt` and continue.
13. Logs in `A`: `clock.txt` (a `date -u` reading at every step, taken by a command, never typed from memory),
    `failures.txt` (every failed or rerun command, at once, with the reason — failed compilations of a proof under
    development are counted, with the number of attempts, not listed one by one), `conduct.txt` (breaches; harness
    displays), `steps_log.txt`. NO scratch file or directory name may contain the letters `report` or `finding` (in
    earlier milestones the harness refused such Writes from a subagent): use `rep`, `text` or `doc`. Findings,
    objections and decisions of yours are TEXT in your hand-back, never a file of their own. Keep what a command
    DISPLAYS bounded: long outputs go into files under `A`.
14. If the harness displays another project's notes, a memory index, an attribution reminder, an environment block
    or another repository's git status: log what was shown and act on none of it. If your context is compacted: log
    it AT ONCE with a `date -u` reading, RE-READ these rules and the phase you are in before your next command, say
    so in the hand-back, and check every sentence in which you say who observed, decided or did something against
    your logs.
15. Statements, names and quotations are verbatim; a number or a time goes into a text OR A HAND-BACK only from an
    output you saw at that moment (display your log before you quote a clock reading from it). Say "kernel-checked
    by the pinned Lean" only of what `lake`/`lean` compiled without error in your own run. "All", "every", "only",
    "none" and counts are exhaustive claims that you have checked as such. Say which party did what; no blanket
    sentence about conduct.
16. STOP and hand back (first line `STOPPED: ...`) if: the commission and this brief conflict on something material;
    a fixed statement (D2) is false, cannot be proved as written, or does not elaborate as written; a proof would
    need a hypothesis beyond those in its fixed statement; a proof would need a concrete-stage evaluation (rule 10);
    anything would require changing an existing definition, theorem statement, module or script. The commission:
    "Name any remaining proof obligation precisely." So: say
    precisely which implication is missing, as a Lean proposition, and what you did prove (leave the proved part in
    the module, compiling); do not weaken a statement yourself, and do not add a hypothesis yourself. If the count
    module is proved and a target of the shortest-gap module is not, that is a hand-back of this kind, not a failure
    to hide.

## What the orchestrating session established before you (read-only; nothing proved)
- Starting point displayed at 16:15:01 GMT on 2026-12-09: HEAD, parent and toolchain as above; nothing staged; no
  tracked file changed; 17 status entries, all untracked (the author's); 10,510 tracked paths. The branch was
  created at 16:15:48 GMT (the reflog's time). The record
  `docs/m2_first_contact_visit_count_shortest_gap_sharing_instruction_verbatim.md` (52 lines; its last 41 are the
  commission) was placed by me at 16:17:32 GMT (its modification time); it is the only change in the tree so far
  (18 status entries, all untracked: the author's 17 and the record).
- The compiled library of the baseline is present under `.lake/build` (ignored by git): my targets file, which
  imports `TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve`, elaborated against it.
- WHERE THE MODULES GO, and why (my reading; tell me if you read the scripts differently). The commission has five
  inherited drivers run on the final tree and their outputs compared with baseline blobs, and the commit is
  additions-only. By my search of the five driver scripts for `Highways` (16:23 GMT): `scripts/verify_parity.sh`
  reads `TurmiteLean/Highways/*.lean` without recursion (its line 394) and the four directories `Plateau`,
  `PlateauSeparation`, `PlateauFirstContact` and `PlateauTerminalSliding` by name (its 42 lines holding `Highways`,
  lines 101 to 592, name no other directory of `TurmiteLean/Highways`); each of the
  four focused drivers compiles every `.lean` file of its own directory (`PlateauSlideFailure`,
  `PlateauTopRightCell`, `PlateauLowerRowSeparation`, `PlateauSouthSupportSide`; lines 491 or 492) and its checker
  fixes the target names of that directory. The root `TurmiteLean.lean` holds no line with `Highways`. So the new
  modules go into a NEW directory beside the others, `TurmiteLean/Highways/PlateauFirstContactVisitCount/` (the
  commission: "Add fresh sibling proof-module paths"), which is outside
  every inherited scan. Do NOT put a file into `PlateauFirstContact` or `PlateauSouthSupportSide`.
- `OPEN/targets_fixed.lean` states the eight targets of D2 as propositions under `#check`; it defines nothing. I ran
  it (`nice -n 19 lake env lean`, 16:22:27 to 16:22:31 GMT, exit 0, no line with error, warning or sorry; output
  `OPEN/targets_fixed_out.txt`): all eight statements ELABORATE against the baseline sources. Nothing in it is
  proved, and I have not tried to prove any of it in Lean.
- The declarations that the commission names or that the statements use, as my search of this round found them
  (file and line of the declaration's first line; check each before you rely on it; I have read statements, NOT
  proofs, except where said):
  - `TurmiteLean/Parity/Lap.lean` (230 lines, read in full by me): `OnGamma` (27), `onGamma_mate` (49),
    `visitCount` (70), `visitCount_le_two` (73), `visitCount_cases` (79), `lapSymbols` (84), `Exchanged` (92),
    `tiling_lap_of_not` (143), `tiling_lap_of` (147), `exchanged_iff` (153), `exchanged_single_iff` (167),
    `not_exchanged_of_zero` (176), `visitCount_zero_iff` (183), `visitCount_one_iff` (221).
  - `TurmiteLean/Parity/Symbols.lean`: `Symbol` (24, `Fin 4`), `parity` (31), `rotorOf` (34), `tiling` (37),
    `increment` (43), `parity_add` (45), `add_increment_zero` (48). `TurmiteLean/Parity/Returns.lean`:
    `lapIter_succ'` (112), `stageCertificate` (174), `stageH1` (179). `TurmiteLean/Parity/Realisation.lean`: `H1`
    (36). `TurmiteLean/Parity/Transport.lean`: `lapIter` (57), `originIter` (73), `natParity` (78), `originIter_eq`
    (87). `TurmiteLean/Parity/ComponentToggle.lean`: `flip0` (62), `rotorOf_flip0` (65), `parity_flip0` (69), the
    field toggle `toggleOn` after line 80.
  - `TurmiteLean/Highways/PlateauSeparation/Shadow.lean`: `labelDifference` (51), `returnMask` (55),
    `labelDifference_admissible` (59), `field_eq_toggle` (66). `TurmiteLean/Parity/ReturnDataBridge.lean`:
    `BlankReturnDataEq` (57). `TurmiteLean/Parity/DecisionDomains.lean`: `historyParity` (269).
  - `TurmiteLean/Highways/PlateauFirstContact/Contact.lean` (195 lines, read in full by me): `SinglePass` (52),
    `FirstSinglePass` (57), `parity_constant_of_no_single_pass` (63), `firstSinglePass_lt` (159),
    `firstSinglePass_three_le` (168). `.../StoppedShadow.lean`: `zero_below` (97). `.../Bounds.lean` (254 lines,
    read in full by me): `parity_eq_one_of_ne` (54), `parity_one_ne_zero` (62),
    `historyParity_blank_const_off_gamma` (69; its proof holds the one-lap label update as a local `have upd`, from
    `stageCertificate_eq_history` and `stageCertificate_succ_τ`), `labelDifference_zero_on_gamma` (93), `gap_bound`
    (116), `gap_bound_parity` (143).
  - `TurmiteLean/Parity/Certificate.lean`: the structure `Certificate` (35) with its fields `cross_consistent`,
    `arc_constant`, `cell_equation`, `origin_label`, `unvisited_zero`; `constant_on_connected` (48), `mate_label`
    (67), `label_arcEntry` (71), `cell_equation_arcs` (79). `TurmiteLean/Parity/Propagation.lean`: `parity_solve`
    (26), `parity_add_zero` (28), `parity_double` (30), `Certificate.gamma_label` (37).
    `TurmiteLean/Parity/History.lean`: `stageCertificate_eq_history` (109). `TurmiteLean/Parity/ContactParity.lean`:
    `stageCertificate_succ_τ` (126). `TurmiteLean/Parity/Companions.lean`: `OnCompanion` (34), and `AttachedAt`,
    `GammaCell`, `gammaCell_iff`, `onGamma_lap_confined` as `SharedBaseCurve.lean` uses them.
  - `TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean` (257 lines, read in full by me):
    `topRight_cell_shared_base_curve` (220) and its seven PRIVATE helpers `arcEntry_label_eq` (94),
    `changeMask_of_sides_ne` (102), `onGamma_next_lap` (126; the one helper that takes the gap equality, used at
    its line 144), `onCompanion_of_onGamma_next` (153), `component_cell_unvisited` (166), `component_tile_agree`
    (182), `connection_transfer` (200). `.../SouthSide.lean`: `topRight_cell_south_support_side` (348).
    `TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean`:
    `topRight_cell_not_connected_lower_support` (121), `singlePass_support_side` (153).
    `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean`: `topRight_cell_ne_first_contact` (262).

## Design decisions (mine; if your analysis shows one is wrong, say so with evidence — do not deviate silently)
**D1 Destination.** A new directory `REPO/TurmiteLean/Highways/PlateauFirstContactVisitCount/` with exactly TWO
modules, both in namespace `TurmiteLean.Highways.PlateauFirstContactVisitCount` (EVERY new declaration, helpers
included, lives in this namespace, so that the later inventory by defining module can recognise it):
- `VisitCount.lean` — the commission's section 1: TC1, TC2, TC3, TG3, TG4;
- `ShortestGap.lean` — the commission's section 2: TE1, TE2, TE3; it imports
  `TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount` and
  `TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve`, and APPLIES the theorem TG3 of the count module in
  the reverse implication.
Each module imports the existing modules it needs and nothing more. `TurmiteLean.lean`, every existing module,
`lakefile.toml`, `lake-manifest.json` and `lean-toolchain` stay unchanged; no aggregator module, no third module.

**D2 The fixed statements and the public surface.** `OPEN/targets_fixed.lean` is the specification. Prove its eight
`#check`ed propositions as the theorems

    firstContact_later_visits_pos                              (TC1, in VisitCount.lean)
    firstContact_later_visits_mod_four                         (TC2, in VisitCount.lean)
    firstContact_four_le_later_visits_of_not_exchanged         (TC3, in VisitCount.lean)
    firstContact_exchanged_of_gap_three                        (TG3, in VisitCount.lean)
    firstContact_later_counts_of_gap_four_of_not_exchanged     (TG4, in VisitCount.lean)
    topRight_cell_shares_iff_onGamma_succ                      (TE1, in ShortestGap.lean)
    topRight_cell_not_shares_iff_onGamma_succ_succ             (TE2, in ShortestGap.lean)
    topRight_cell_onGamma_succ_xor_succ_succ                   (TE3, in ShortestGap.lean)

each with the proposition's binders and hypotheses as arguments in the same order and with the bound names of the
file in the conclusion, so that `@<name>` has exactly the checked proposition as its type. The common arguments, in
this order: `(u v ρ : Nat)`, `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`, `FirstSinglePass u v ρ`;
then the gap equality where the target has one (`v = u + ρ + 3` in TG3, TE1, TE2, TE3; `v = u + ρ + 4` in TG4); then
`(y : Cell)` with `SinglePass u v ρ y` (section 1; in TC3 and TG4 followed by
`¬ Exchanged (lapIter (u + ρ) Parity.blank) y`) or `(c : Cell)` with its top-right conjunction (section 2; bound
name `d`). Write `Parity.blank` where the file does, the two times as
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport u` and `... v`, in full, and the sum exactly as the
file writes it:
`((List.range (v - (u + ρ + 1))).map (fun k => visitCount (lapIter (u + ρ + 1 + k) Parity.blank) y)).sum`.

These eight are the ONLY public declarations. Every helper is a `private theorem`. The modules contain NO `def`,
`abbrev`, `instance`, `structure`, `notation`, `macro`, `syntax`, `attribute` or `set_option` command (each would
add declarations to the inventory or is rejected by the later scan). In particular the commission's S(y) gets NO
definition of its own: the public statements carry the sum written out (the commission:
"A sum over offsets in List.range (v - (r + 1)) is equivalent."
and "Keep the new public statements usable independently of the paper chronology.").
If a proof seems to need more heartbeats, split it into helpers instead. If the shortest-gap module needs a fact
that the count module or `SharedBaseCurve.lean` proves privately, prove it again privately in the new module (the
commission: "Private helpers in frozen modules are proof guides.")
and name its model in the docstring; or tell me which helper of YOUR count module you would rather make public,
why, and what you propose — do not decide that alone.

Notes on the specification (mine; check each, and tell me if one is wrong):
- **The cell is PRESCRIBED in every target.** In section 1 the commission says
  "Keep y fixed as the contact supplied in the statement."
  — `y` is bound before `SinglePass u v ρ y`, and every conclusion is about that cell. In section 2 `c` is bound
  before its top-right conjunction, the conjunction of the public theorems at 45687bc3 character for character, and
  q★ is the literal `⟨c, Side.south⟩`; `y` and `b` inside "Shares" are existential.
- **No extra hypothesis.** No target has a lower bound or a parity hypothesis on ρ (ρ = 3 belongs to TG3 and to
  section 2: the gap equality `v = u + ρ + 3` forces ρ odd through `gap_bound_parity`, which is a remark, not a
  hypothesis), none has a hypothesis on `BlankReturnDataEq (u + 2) (v + 2)` in either direction, on a history label,
  on an exchange on a curve, or a preselected sharing contact (the commission:
  "Use no hypothesis about the +2 slide, the history label at q★, an exchange on its curve, or a preselected sharing contact."). `u < v` is kept in every target
  although a gap equality implies it (the commission's first sentence of section 1 lists it).
- **Route for section 1: follow the commission step by step; where you depart from it, say where and why.** In my
  reading, with r = u + ρ and cₘ(y) = `visitCount (lapIter m Parity.blank) y`:
  (c1) *The total increment.* The commission: "Derive the law from lapIter_succ', lapSymbols, field_eq_toggle, flip0, zero_below and exchanged_single_iff."
  By `lapIter_succ'` and `lapSymbols` each lap adds `increment` of its visit count to the symbol, in `Fin 4`; over
  the laps u, …, v − 1 the symbol at `y` changes by the increment of the sum of the counts (a symbolic induction on
  the number of laps, at variable indices). By `field_eq_toggle` and `flip0` the symbol at a mask cell changes from
  u to v by 1 if it is even and by 3 if it is odd:
  "At a mask cell the total increment from u to v is 1 modulo 4 for an even starting symbol and 3 modulo 4 for an odd one."
  (c2) *Removing the laps up to r.* `zero_below` gives count 0 at `y` for every lap u + k with k < ρ; `SinglePass`
  gives count 1 at r: "Remove the single visit on r." The symbol at r is the
  symbol at u, and `exchanged_single_iff` reads the exchange at r off its parity. This gives TC2.
  (c3) *Strict positivity, TC1.* "For strict positivity use a support side of this y, the constancy of its history off the origin curves and labelDifference_zero_on_gamma through r. A residue of zero alone allows an empty tail." A support
  side is supplied by `singlePass_support_side`; if every later count were 0, no side of `y` would lie on a later
  origin curve (`visitCount_zero_iff`), the support side lies on no origin curve up to r
  (`labelDifference_zero_on_gamma`), so its history label would be the same at v as at u
  (`historyParity_blank_const_off_gamma`), against the label difference 1 (`parity_double`).
  (c4) *TC3* from TC1 and TC2 (the commission: "In particular, an unexchanged contact needs at least four further visits counted with multiplicity.").
  (g) *The two consequences, TG3 and TG4.* The commission: "Use stageH1 (Parity/Returns.lean:179), the definition of H1 (Parity/Realisation.lean:36), and the actual symbol update. An unexchanged singleton starts even and leaves an odd symbol at r + 1. A lap entering with an odd symbol can contribute at most one visit. With two remaining laps the sum is at most three. With three remaining laps it must be four. If the first count were zero, the second lap would still enter odd. If the first two counts were one each, the third would enter odd."
  The parity bookkeeping is on the symbol at `y` at the variable indices r + 1, r + 2, r + 3 (`parity_add`, the
  parity of `increment` of 0, 1, 2 by a finite table); `stageH1 Parity.blank blank_blockAligned m` gives `H1` at
  every stage, so a lap entering with an odd symbol has count at most 1.
  The commission's sentences after these ("This removes (0,2,2) and (1,1,2) from the count-only list at line 92 of the paper audit. Give this as a necessary local condition. The three failure triples in its table describe first-visit, first-exchange and sweep laps and are a different classification.")
  concern the REPORT of a later phase: TG4 is "a necessary local condition", and
  the module states nothing about the audit's table.
- **Route for section 2: follow the commission step by step; where you depart, say where and why.** With r = u + ρ,
  q★ = `⟨c, Side.south⟩`, δ = `labelDifference u v` and v = r + 3:
  (e0) δ q★ = 1 by `topRight_cell_south_support_side` at the prescribed `c`. As in `onGamma_next_lap`, but with the
  gap 3: some lap u + m with m < v − u has q★ on its origin curve, none with m ≤ ρ has, so q★ lies on Γ_{r+1} or
  on Γ_{r+2} (the commission: "Only r + 1 and r + 2 lie strictly between r and v.").
  (e1) *From next-lap membership to Shares.* "For the implication from next-lap membership, reuse the reasoning in TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean:153–253 and the public south-side and lower-row theorems. Supply the attachment and transfer its connection from Tᵣ to Tᵤ under whole-component tile agreement. The equality-case theorem itself takes v = r + 2."
  In my reading of `SharedBaseCurve.lean`, of its helpers only `onGamma_next_lap` takes the gap equality; the steps
  from `onCompanion_of_onGamma_next` to the end of the public proof (lines 153 to 253) do not. If your helper for
  this implication needs no gap equality, give it none and say so in its docstring.
  (e2) *From Shares to next-lap membership.* "For the reverse implication, the visit-count result above gives exchange at r for the sharing contact y. Its support side b is off Γᵣ and the other arc is traversed. Use the flip law and history-label constancy to identify the earlier label at b with natParity (r + 1). The base connection gives the same earlier label at q★. The first later lap carrying q★ has the parity of that label by gamma_label and historyParity_blank_const_off_gamma."
  In my reading: TG3 gives `Exchanged (lapIter (u + ρ) Parity.blank) y` for the sharing contact, hence an odd
  symbol at r (`exchanged_single_iff`); the stage certificate at r (`stageCertificate Parity.blank
  blank_blockAligned (u + ρ)`, whose labels are the history labels by `stageCertificate_eq_history`) gives the two
  arcs of `y` different labels (`cell_equation`, `cell_equation_arcs`), the arc on Γ_r carrying the origin label
  (`gamma_label`, `originIter_eq`), so the support side `b`, which is off Γ_r, carries the other one; `b` is off
  every Γ_{u+k} with k ≤ ρ, so its label at u is its label at r; the base connection carries that label to q★
  (`constant_on_connected` for the stage certificate at u); and the first lap after r that carries q★ has that
  label as its origin label, which fixes its parity. CHECK each of these against the sources: the commission asks
  "Justify each time index and tiling." — for every label say at which
  return index it is read and for every connection in which tiling it holds.
  (e3) *Exclusivity, TE3, and the complementary statement, TE2.* "For exclusivity one may use the parity update at the fixed half-edge over these two laps, or its one-departure argument."
  The parity update: the label at q★ changes between u and v by the number of laps in [u, v) that carry q★, modulo
  2, and δ q★ = 1. TE2 then follows from TE1 and TE3.
  The commission also says: "An alternative proof of the exact contracts is welcome."
- **What must NOT be proved, stated or suggested.** No module asserts that a pair (u, v) with these hypotheses
  exists, nor that none exists; none decides which of Γ_{r+1}, Γ_{r+2} carries q★; none states anything about a
  gap larger than the one in its hypothesis, base anchors, terminal pairs or reachability (the commission:
  "Keep base-anchor and terminal reachability audits for later.").

**D3 Documentation in the modules.** Each module opens with a docstring that says: new in the M2 milestone of
2026-12-09; what it formalises (the paper deductions of section 6 of
`docs/m2_larger_gap_first_contact_shared_curve_audit.md`: the count law for the count module, with the two
short-gap consequences, of which the one at v = r + 4 is new; the v = r + 3 equivalence for the shortest-gap
module); that it changes no existing module, definition or theorem statement; what it proves, with the sum, the
exact times, the half-open footprint, the tilings and the label difference written out; which hypotheses each
theorem has and which it does not have; how each proof goes, step by step, naming the helper of each step; what it
inherits (name the declarations) and which private helpers of frozen modules it proves again; that every theorem is
CONDITIONAL on its hypotheses and that the module does not assert that such a pair of returns exists; what stays
open or outside (the last note of D2). Each public theorem has a docstring in plain words. Each private helper has
a one-line docstring. End each module with `#print axioms` for each of its public theorems. The later source scan
rejects, ANYWHERE in a module (docstrings and comments included): the words `sorry`, `admit`, `axiom` (singular),
`native_decide`, `unsafe`, `implemented_by` as whole words, and the substrings `#eval`, `#reduce`, `#compile`,
`run_cmd`, `run_elab`, `run_meta`, `builtin_initialize` and `set_option` (my reading of lines 108 and 109 of
`scripts/plateau_south_support_side/check_outputs.py`; check it). In the code (comments and strings removed) it
also rejects `@[` and, ANYWHERE as a whole word, every declaration and command word that its header lists
(`instance`, `attribute`, `notation`, `macro`, `syntax`, `elab`, `opaque`, `partial`, `initialize`, `export`, `def`,
`abbrev`, `structure`, `inductive`, `class`, `deriving`, `infix`, `prefix`, `postfix` and their variants — so none
of these words may be used even as a local name); and it expects each `theorem` at the start of a line, after at
most `private`, followed by a name without a dot (a private helper is named `[A-Za-z][A-Za-z0-9_']*`, a public
theorem by its target short name). Check that reading too (the header of that file and its lines 108 to 121).

## Phase 1 — the modules (the only repository change: two new files in one new directory)
0. Preflight, read-only: `date -u`; HEAD; `branch --show-current`; the status per rule 4 (expected 18 lines; among
   them the one line of the record); nothing staged (`diff --cached --name-only`, 0 lines); create `A` and
   `A/private`; `nice -n 19 lake env lean --version`. Log the clock.
1. Read the commission and `OPEN/*` in full; read `REPO/AGENTS.md` in full; read the record and section 6 of the
   paper audit with what it cites of its sections 3 to 5 (rule 8); read the modules that hold the declarations
   listed above, and whatever else you need (named files only; rule 7). Read the actual theorem statements; do not
   rely on the summaries in the audit or in this brief where a repository declaration exists.
2. THE COUNT MODULE. Create
   `/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean` and
   prove TC1, TC2, TC3, TG3, TG4. Compile one process at a time. When it is final:
   `nice -n 19 lake build TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount` with its output kept in
   `A/build_VisitCount.txt`; then the final module explicitly,
   `nice -n 19 lake env lean /Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean`,
   output in `A/lean_VisitCount.txt`. Record its sha256 in your log before you begin the second module.
3. THE SHORTEST-GAP MODULE. Create
   `/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean` and
   prove TE1, TE2, TE3, applying TG3. When it is final:
   `nice -n 19 lake build TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap`, output in
   `A/build_ShortestGap.txt`; then `nice -n 19 lake env lean` on the final file, output in `A/lean_ShortestGap.txt`.
   If you had to change the count module while working on this one, rebuild it as in step 2 under new output names
   and say so.
4. The repository build `nice -n 19 lake build`, output in `A/build_repository.txt` (start it in the BACKGROUND,
   rule 9; if Lake rebuilds inherited modules, let it finish and say so). Record every warning verbatim; the final
   modules compile without warnings.
5. Conformance, by your own run and SEPARATELY WRITTEN (the commission:
   "Check the contracts with separately written Lean examples, including the prescribed c★ from topRight_cell_ne_first_contact. Capture the elaborated signatures."; I am writing
   a second set of my own, which you will not see before yours is frozen): `A/conform.lean` imports your two modules
   AND `TurmiteLean.Highways.PlateauTopRightCell.FirstContact` and, in a namespace of its own, writes the contracts
   FROM THE COMMISSION'S NOTATION — a local `abbrev TopRight (F : List Cell) (c : Cell) : Prop` that is the
   displayed conjunction, local abbreviations for t, F, σₘ, Tₘ, δ, cₘ(y), for the sum S and for the proposition
   Shares as the commission's sections 1 and 2 define them — and contains these `example`s, each closed by the
   published theorems applied to hypotheses, with anonymous-constructor plumbing and index arithmetic only:
   (i) the count law for a prescribed first-contact cell `y`: `0 < S` together with both residue cases;
   (ii) the "In particular": an unexchanged contact has `4 ≤ S`;
   (iii) the two consequences, at v = r + 3 and at v = r + 4;
   (iv) TE1, TE2 and TE3 for a prescribed top-right cell;
   (v) THE BINDING EXAMPLE: for odd `u < v`, `BlankReturnDataEq u v`, `FirstSinglePass u v ρ` and
   `v = u + ρ + 3`, obtain the cell from `topRight_cell_ne_first_contact` ONCE and prove, for that very cell: its
   top-right conjunction, its one departure, that it differs from every first-contact cell, the label 1 at its south
   side (by `topRight_cell_south_support_side`), and the conclusions of TE1, TE2 and TE3 at its south side;
   (vi) TG3 and TE1 with `FirstSinglePass u v 3` (no lower bound on ρ is assumed; the gap equality then reads
   v = u + 6);
   (vii) TC2 and TE1 each with `BlankReturnDataEq (u + 2) (v + 2)` as an additional, unused hypothesis, and each
   with its negation as an additional, unused hypothesis (no slide outcome is assumed);
   (viii) the eight propositions of `OPEN/targets_fixed.lean`, generated from that file by script and not retyped,
   as `example : <proposition> := @<name>`.
   Then, for each of the eight theorems, `#check @<name>` twice, once plainly and once under
   `set_option pp.proofs true in` (the plain form prints the proof argument of `returnTime` as `⋯`), and
   `#print axioms <name>`. (The star of c★ is not an identifier character: write `c`.) Run
   `nice -n 19 lake env lean /private/tmp/claude-501/s/287161708042/scratchpad/fcv/conform.lean` with the output in
   `A/conform_out.txt`. Allowed dependencies: `propext`, `Classical.choice`, `Quot.sound` only.
6. Inventory by defining module, by your own run: `A/inventory.lean` imports the two modules and lists, sorted,
   every constant of the environment whose DEFINING MODULE is one of the two new modules (private and generated
   auxiliary constants included), each with its kind (theorem, definition, ...), its module and whether it is
   private — the technique of `scripts/plateau_south_support_side/KernelAudit.lean`. Output
   `A/inventory_out.txt`. Report the total, the count per module, the public names (exactly eight expected: five
   and three), the kinds, and EVERY constant whose name does not lie in the namespace or is generated: the later
   audit must know them.
7. Scans by script, output `A/scan.txt`: the modules contain none of the tokens of D3's last sentences; list every
   `decide`, `rfl`, `simp`, `omega` call whose goal mentions a numeral index or time of `lapIter`, `visitCount`,
   `returnTime`, `walkFootprint`, `tiling`, `historyParity` or a counter — there should be none (the numerals of the
   statements are the offsets 1 to 4 added to variable indices, the modulus 4 with its residues 0 and 2, the visit
   counts 1 and 2, the bound 4, the cell coordinate 0 and the parities 0 and 1, which are not concrete indices or
   times) — each with its line and what it proves.
8. State check, read-only: the status per rule 4 (expected 19 lines: the 18 of step 0 and the new directory);
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks diff --stat` (empty: no tracked file changed);
   nothing staged; `shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_fcv/tracked.sha256`
   with its output in a file under `A` and the count of lines ending `: OK` (expected 10,510) and of other lines
   (expected 0) in your log.

## Later phases (do NOT start them; each needs my go-ahead)
A focused driver for the new declarations under a new folder of `scripts/` (signatures and the contract examples;
an inventory by defining module with exact kernel identities and dependencies, compared with an independent
inventory from the compiled environment; the source scan), modelled on `scripts/plateau_south_support_side/`; the
exporter and nanoda check of the full dependency closure from an isolated final-source snapshot with the valid,
ill-typed, forbidden-dependency and public-target proof-body mutation controls (run by the session; you run no
build while it runs); ONE run each of the five inherited drivers and of the new one, serially, each into a
genuinely fresh destination, with the inherited outputs compared byte for byte against their baseline blobs; then
the report and the evidence, each text read adversarially by the other party before anything is placed; ONE local
commit of explicit paths. Keep your logs so that each file's maker can be named.

## Hand-back 1 (through your final message; concise; findings as TEXT here, in no file)
First line `PHASE 1 COMPLETE: both modules compiled; nothing staged` or `STOPPED: ...`. Then, each on its own: each
module (lines, bytes, sha256, its import list); what compiled, with times and every warning; the repository build's
last line; conformance (the examples of step 5, all accepted or which not; the `#check` outputs verbatim); the
dependencies printed by `#print axioms` for each theorem; the inventory (total, per module, the eight public names,
every private helper with its statement in one line, every generated constant, every constant outside the
namespace); for section 1, WHERE (module lines, helper names) each of the steps (c1) to (c4) and (g) is carried
out, where the sum over `List.range` is split, where `zero_below`, `field_eq_toggle`, `flip0`, `stageH1` and
`exchanged_single_iff` enter, and how positivity is obtained; for section 2, WHERE each of (e0) to (e3) is carried
out, which private helpers of `SharedBaseCurve.lean` you proved again and whether you changed them, whether the
helper for (e1) takes the gap equality, and FOR (e2) AT WHICH RETURN INDEX EACH LABEL IS READ AND IN WHICH TILING
EACH CONNECTION HOLDS, step by step; where TG3 is applied; where a proof departs from the commission's route, and
why; every use listed by the scan of step 7; anything of a target not achieved exactly as fixed, with the first
missing implication as a Lean proposition and the strongest checked result; any design objection (D1 and D2 above
all: the absence of a definition for S, and whether you read the inherited drivers as I do); any note of this brief
that is wrong; anything in the commission that this brief gets wrong; every failure, rerun, breach and harness
display with its clock reading — count your messages with more than one tool call, your commands with a relative
repository path and your commands with a second `cd` before you write "none"; whether your context was compacted,
with the clock reading you logged; what you did NOT do.
