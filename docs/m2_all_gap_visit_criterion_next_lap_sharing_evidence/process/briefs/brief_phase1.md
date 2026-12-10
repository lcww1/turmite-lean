# Brief — M2: all-gap visit criterion and public next-lap sharing (branch `lean/m2-all-gap-visit-criterion-next-lap-sharing-2026-12-09`): Phase 1 (the two Lean modules)

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_agv.txt` (56 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of an
existing Lean source, definition or theorem statement, a change of a verifier or of one of its drivers, a change of
the default branch, or any network use.

The commission asks for two public Lean theorems that hold at EVERY admissible gap (its section 1: A, the visit
criterion; B, the next-lap sharing), a report that also corrects two passages of the previous report (its section
2), their verification, and one additions-only local commit (its section 3). THIS PHASE IS THE TWO LEAN MODULES
ONLY: the module of A first, then the module of B, which applies A. Do not draft the report now, and write no
driver.

The commission's first paragraph reports an independent review ("The independent review accepts the eight public theorems and kernel evidence"
at the baseline commit). Neither of us has that review's text: we have this sentence. The commission also says:
"Proving Visit(c) for every strict-gap pair remains an open problem outside this commission." Nothing in this milestone claims otherwise: both theorems are
conditional, and neither asserts that a pair of returns with these hypotheses exists.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (the only writable project tree; the branch is created; HEAD is
  `0a9680affec2892970485187bed6015164346875`, the commission's baseline; its one parent is
  `91357a8bafa38c51d3ad9a3112c0713e6395fc02`; `lean-toolchain` is `leanprover/lean4:v4.34.1`).
- `SP` = `/private/tmp/claude-501/s/287161708042/scratchpad`
- `A` = `SP/agv` (YOUR scratch; it does not exist yet: create it, and `A/private` in it). `OPEN` =
  `SP/agv_inputs_open` (read-only: this brief; `commission_agv.txt`, the author's 56 lines extracted by script from
  the session record, sha256 `2a78d437ea7243d1daad829a4cbbe8b167293085be7db2aef686960ead5751dd`; `targets_fixed.lean`
  (69 lines) with its output `targets_fixed_out.txt` (45 lines); `lean_files_no_replay.txt`, the 337 tracked Lean
  files of the library outside the six closed modules: the root `TurmiteLean.lean` and 336 files under
  `TurmiteLean/`).
- `B` = `SP/baseline_agv` (read-only hash lists taken before any work). In this phase you use ONE of its files:
  `tracked.sha256` (11,095 files). You do not open its other files.
- Every other folder under `SP` is mine or belongs to an earlier milestone: do not list, read or write there
  (`SP/review_agv`, `SP/fcv`, `SP/review_fcv` and the others). Your texts are to be written from the sources, not
  from my notes.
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
   or `m2_all_gap_visit` (a `/usr/bin/grep -E` over that file).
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
   `m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md` (the commission's record, 67 lines);
   `m2_larger_gap_first_contact_shared_curve_audit.md` (124 lines; the paper audit whose section 4, lines 53 to 65,
   holds the criterion that A formalises). Under `scripts`: `plateau_first_contact_visit_count/KernelAudit.lean`
   (82 lines; the inventory technique, step 6) and `plateau_first_contact_visit_count/check_outputs.py` (533 lines;
   its header and its token lists, which a later source scan of your modules will apply). Nothing inside any
   `REPO/docs/*_evidence` folder or any other folder under `REPO/docs` is opened, listed or searched, no other file
   under `REPO/docs` is opened (the previous report included: its two passages are the business of a later phase),
   and no search list is built from a git filter that can reach `docs/`. All these files are FROZEN: read, never
   changed. Nothing under `/Users/liamwelsh/.codex/` or `~/.claude` is read, listed, written or executed by you;
   nothing under the harness's `tasks/` or `tool-results/` folders is opened.
9. Lean and Lake: run them only with the repository as working directory; check `lake env lean --version` once and
   log it (expected: version 4.34.1). No toolchain or dependency change, no `lake update`, no `lake clean`, no
   `elan` command. ONE build or checker process at a time, ALWAYS as `nice -n 19 ...`; never start a second while
   one runs. A run that may take longer than about two minutes is started with the Bash tool's BACKGROUND option,
   its output redirected by the command itself into a file under `A`, with a line holding the exit status and
   `date -u` written by the same command line when it ends; between such a launch and the harness's completion
   notice: NO Bash command at all (text work with Write, Edit and Read on your own files is allowed). In this phase
   you run ONLY: `lake env lean --version`,
   `lake build TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion`,
   `lake build TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing`, `lake env lean <one file>` and, once
   at the end, the repository build `lake build`. You do NOT run `scripts/verify_parity.sh`, another verifier
   script, an exporter or nanoda.
10. The commission's exclusions, to the letter. No `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`,
    `implemented_by` (the commission: "Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts.").
    "No stage evaluation anywhere, including scratch, #eval or #reduce. No empirical runs, trajectory replay, Golly, M5 work or Addendum 4." So: no `#eval`, no `#reduce`, scratch probes
    included; all reasoning symbolic, at the VARIABLE return indices u, v, ρ. No module, probe or scratch
    calculation constructs or evaluates a concrete stage — no `decide`, `rfl`, `simp`, `omega` or `norm_num` whose
    goal evaluates a lap, a field `lapIter n ...`, a visit count, a history label, a counter, a return time, a walk,
    a footprint, a tiling or a curve at a concrete numeral index or time. Allowed: symbolic induction; arithmetic on
    indices, offsets, times, visit counts and cell coordinates; finite case tables over symbols, parities, rotors,
    tiles and sides (as the existing `cases t <;> cases s <;> decide` lemmas do); offsets added to the variable
    indices; definitional unfolding of a definition at a variable index.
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
    output you saw at that moment (display your log before you quote a clock reading from it). Say `kernel-checked
    by the pinned Lean` only of what `lake`/`lean` compiled without error in your own run. `All`, `every`, `only`,
    `none` and counts are exhaustive claims that you have checked as such. Say which party did what; no blanket
    sentence about conduct.
16. STOP and hand back (first line `STOPPED: ...`) if: the commission and this brief conflict on something material;
    a fixed statement (D2) is false, cannot be proved as written, or does not elaborate as written; a proof would
    need a hypothesis beyond those in its fixed statement; a proof would need a concrete-stage evaluation (rule 10);
    anything would require changing an existing definition, theorem statement, module or script. In that case say
    precisely which implication is missing, as a Lean proposition, and what you did prove (leave the proved part in
    the module, compiling); do not weaken a statement yourself, and do not add a hypothesis yourself. If A is
    proved and B is not, that is a hand-back of this kind, not a failure to hide.

## What the orchestrating session established before you (read-only; nothing proved)
- Starting point, by my state check of 22:49:14 GMT on 2026-12-09: HEAD and toolchain as above; nothing staged; no
  tracked file changed; 18 status entries, all untracked: the author's 17 and the record
  `docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md` (67 lines; its last 56 are the
  commission), which I placed at 22:44:52 GMT (its modification time) and which is the only change in the tree so
  far; 11,095 tracked paths. The branch was created at 22:43:31 GMT (the reflog's time).
- The compiled library of the baseline is present under `.lake/build` (ignored by git): my targets file, which
  imports `TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap`, elaborated against it.
- WHERE THE MODULES GO, and why (my reading; tell me if you read the scripts differently). The commission has six
  inherited drivers run on the final tree and their outputs compared byte for byte with baseline blobs, the commit
  is additions-only, and of the accepted module it says
  "The accepted module and its recorded inventory are to stay intact."
  By my search of the six driver scripts for `Highways` (22:51 GMT): `scripts/verify_parity.sh` reads
  `TurmiteLean/Highways` with the non-recursive pattern `*.lean` (its line 394) and names the four directories
  `Plateau`, `PlateauSeparation`, `PlateauFirstContact` and `PlateauTerminalSliding` (its 42 lines holding
  `Highways` name no other directory of `TurmiteLean/Highways`); each of the five focused drivers names exactly one
  directory, its own (`PlateauSlideFailure`, `PlateauTopRightCell`, `PlateauLowerRowSeparation`,
  `PlateauSouthSupportSide`, `PlateauFirstContactVisitCount`), and the fifth compiles and inventories EVERY `.lean`
  file of `TurmiteLean/Highways/PlateauFirstContactVisitCount` (its lines 496 and 514). The root `TurmiteLean.lean`
  holds no line with `Highways`. So a new file inside `PlateauFirstContactVisitCount` would change that driver's
  outputs; the new modules go into a NEW directory beside the nine existing ones,
  `TurmiteLean/Highways/PlateauAllGapSharing/`, which is outside every inherited scan. This is how I read the
  commission's "Give its mathematical statement an ordinary importable public name in a fresh sibling module." Do NOT put a file into an existing
  directory.
- `OPEN/targets_fixed.lean` states the two targets of D2 as propositions under `#check`; it defines nothing. I ran
  it (`nice -n 19 lake env lean`, most recently 22:52:27 to 22:52:31 GMT, exit 0, no line with error, warning or
  sorry; output `OPEN/targets_fixed_out.txt`): both statements ELABORATE against the baseline sources. Nothing in it
  is proved, and I have not tried to prove any of it in Lean.
- The declarations that the commission names or that the statements use, as my search of this round found them
  (file and line of the declaration's first line, displayed at 22:50:40 GMT; check each before you rely on it; I
  have read the statements quoted in D2's notes, NOT the proofs, except where said):
  - `TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean` (377 lines): `topRight_cell_south_support_side`
    (348; arguments `u v hu hv huv h c hc`, no ρ).
  - `TurmiteLean/Highways/PlateauSeparation/Shadow.lean` (218 lines): `labelDifference` (51), `returnMask` (55; it
    is `changeMask (labelDifference i j)`), `labelDifference_admissible` (59), `field_eq_toggle` (66).
  - `TurmiteLean/Highways/PlateauFirstContact/Contact.lean` (195 lines): `SinglePass` (52), `FirstSinglePass` (57),
    `firstSinglePass_lt` (159). `.../Bounds.lean` (254 lines): `parity_one_ne_zero` (62),
    `historyParity_blank_const_off_gamma` (69), `labelDifference_zero_on_gamma` (93; for every `k ≤ τ` and every
    half-edge on the origin curve of `lapIter (i + k) Parity.blank`). `.../StoppedShadow.lean` (280 lines):
    `zero_below` (97), `mask_positive_iff_singlePass` (151; `(returnMask i j x ∧ 0 < visitCount (lapIter (i + τ)
    Parity.blank) x) ↔ SinglePass i j τ x`).
  - `TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean` (164 lines):
    `topRight_cell_not_connected_lower_support` (121; arguments `u v hu hv huv h c hc y (hy : y.2 ≤ -1) b hb s`,
    conclusion `¬ (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, s⟩ ⟨y, b⟩`), `singlePass_support_side` (153).
  - `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` (284 lines): `topRight_cell_ne_first_contact`
    (262).
  - `TurmiteLean/Parity/Companions.lean` (131 lines): `AttachedAt` (30), `OnCompanion` (34), `GammaCell` (38),
    `gammaCell_iff` (43), `onGamma_lap_confined` (93). `TurmiteLean/Parity/Lap.lean` (230 lines): `OnGamma` (27),
    `onGamma_mate` (49), `Exchanged` (92), `tiling_lap_of_not` (143), `not_exchanged_of_zero` (176),
    `visitCount_zero_iff` (183). `TurmiteLean/Parity/ContactPersistence.lean` (177 lines): `connected_iff_of_agree`
    (47). `TurmiteLean/TilingConnectivity.lean` (22 lines): `CurveConnected` (17), `curve_equivalence` (18).
    `TurmiteLean/Parity/Certificate.lean` (110 lines): `Certificate` (35), `constant_on_connected` (48).
  - `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean` (505 lines; I read its lines 126 to 260):
    the PRIVATE helpers `arcEntry_label_eq` (130), `changeMask_of_sides_ne` (138), `onCompanion_of_onGamma_next`
    (162), `component_cell_unvisited` (175), `component_tile_agree` (191), `connection_transfer` (209) and
    `shares_of_onGamma_succ` (222; its conjunction on `c` at lines 224 to 232, its conclusion at lines 234 and 235,
    its proof to line 256); the three public theorems of that module at lines 425, 455 and 481. None of the seven
    helpers takes a gap equality, by my reading of their statements.

## Design decisions (mine; if your analysis shows one is wrong, say so with evidence — do not deviate silently)
**D1 Destination.** A new directory `REPO/TurmiteLean/Highways/PlateauAllGapSharing/` with exactly TWO modules, both
in namespace `TurmiteLean.Highways.PlateauAllGapSharing` (EVERY new declaration, helpers included, lives in this
namespace, so that the later inventory by defining module can recognise it):
- `VisitCriterion.lean` — the commission's A: the theorem TA and its private helpers;
- `NextLapSharing.lean` — the commission's B: the theorem TB and its private helpers; it imports
  `TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion` and APPLIES the public theorem TA (the commission:
  "The attachment cell then witnesses Visit(c), so A gives Shares(c).").
  So ONE import, `import TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing`, gives both public names.
Each module imports the existing modules it needs and nothing more. Neither imports
`TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap` unless a proof needs one of its PUBLIC theorems
(I expect none does; tell me if you find otherwise): its private helpers cannot be reached from another module, so
the ones you need are proved again privately. `TurmiteLean.lean`, every existing module, `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain` stay unchanged; no aggregator module, no third module.

**D2 The fixed statements and the public surface.** `OPEN/targets_fixed.lean` is the specification. Prove its two
`#check`ed propositions as the theorems

    topRight_cell_shares_iff_visit              (TA, in VisitCriterion.lean)
    topRight_cell_shares_of_onGamma_succ        (TB, in NextLapSharing.lean)

each with the proposition's binders and hypotheses as arguments in the same order and with the bound names of the
file in the conclusion, so that `@<name>` has exactly the checked proposition as its type. The arguments, in this
order: `(u v ρ : Nat)`, `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`, `FirstSinglePass u v ρ`, then
`(c : Cell)` with its top-right conjunction (bound name `d`), and in TB then
`OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩`. Write `Parity.blank` where the file does and the two
times as `returnTime Parity.blank blank_blockAligned.finiteRotorSupport u` and `... v`, in full. TA's conclusion is
the equivalence of the two existential statements, the left one with the bound names `y`, `b` and the conjuncts
in the commission's order (single pass, row, label, connection), the right one with the bound names `z`, `s` and
the conjuncts in the commission's order (connection, then the positive visit count of the lap `u + ρ` at `z`).

These two are the ONLY public declarations. Every helper is a `private theorem`. The modules contain NO `def`,
`abbrev`, `instance`, `structure`, `notation`, `macro`, `syntax`, `attribute` or `set_option` command (each would
add declarations to the inventory or is rejected by the later scan). In particular the commission's Shares(c) and
Visit(c) get NO definition of their own: the public statements carry both written out. If a proof seems to need
more heartbeats, split it into helpers instead.

Notes on the specification (mine; check each, and tell me if one is wrong):
- **The cell is PRESCRIBED and its south side is literal.** `c` is bound before its conjunction, the conjunction of
  `ShortestGap.lean` lines 224 to 232 character for character, and q★ is the literal `⟨c, Side.south⟩` at every
  occurrence in both statements; `y`, `b`, `z`, `s` are existential.
- **No extra hypothesis.** The commission: "Both contracts must elaborate with free u, v and ρ under the listed hypotheses. Omit gap equalities and inequalities, a lower bound on ρ, slide or terminal hypotheses, and any assumption selecting a sharing contact." So
  neither target has a gap equality or a gap inequality (the only order hypothesis is `u < v`), a lower bound or a
  parity hypothesis on ρ, a hypothesis on `BlankReturnDataEq (u + 2) (v + 2)` in either direction, a terminal
  hypothesis, or a preselected contact. TB has "under exactly the same base hypotheses"
  as TA plus its one premise on the lap `u + ρ + 1`.
- **The right-hand side of TA is bare.** The commission: "The visit is to the cell z. The side s witnesses incidence in the base tiling Tᵤ. The right-hand side has no row, mask, label, exchange or OnGamma condition on ⟨z,s⟩." The count is
  `visitCount (lapIter (u + ρ) Parity.blank) z` at the CELL `z`; the side `s` occurs only in the connection, which
  holds in the tiling of the stage field at `u`.
- **Route for A: follow the commission step by step; where you depart from it, say where and why.**
  "In the forward direction take z = y and s = b. In the reverse direction keep the supplied z and s as the sharing witnesses." Forward: from the sharing witnesses `y`, `b` take
  `z = y`, `s = b`; `SinglePass u v ρ y` gives the positive count (read `SinglePass` at `Contact.lean` line 52).
  Reverse, for SUPPLIED `z` and `s`: "Apply topRight_cell_south_support_side and labelDifference_admissible to get δ⟨z,s⟩ = 1 along the base connection."
  "A positive visit to z supplies a side on Γᵣ by gammaCell_iff. Its label difference is zero by labelDifference_zero_on_gamma at offset ρ." "Use the two values and base arc constancy to put z in returnMask u v. Apply mask_positive_iff_singlePass, then exclude z.2 ≤ −1 with topRight_cell_not_connected_lower_support on the same connection."
  "A private pointwise lemma is a convenient way to retain those witnesses." So I ask for ONE private lemma of this shape (name it
  as you like), from which the reverse direction of TA is an anonymous-constructor step and which the docstrings
  and the later report can cite:

      for the base hypotheses and the prescribed c, and for every z : Cell and s : Side with
        (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨z, s⟩  and
        0 < visitCount (lapIter (u + ρ) Parity.blank) z :
      SinglePass u v ρ z ∧ 0 ≤ z.2 ∧ labelDifference u v ⟨z, s⟩ = 1

  In my reading of the statements: `labelDifference_zero_on_gamma u v ρ hu hv h hρ ρ (Nat.le_refl ρ)` gives the
  label 0 on the origin curve of the lap `u + ρ`; the mask step has its model in the private
  `changeMask_of_sides_ne` of `ShortestGap.lean` (two sides of one cell with different label differences put the
  cell in the change mask of an admissible change); `mask_positive_iff_singlePass u v ρ hu hv h hρ z` turns mask
  and positive count into `SinglePass u v ρ z`; and `topRight_cell_not_connected_lower_support` at the side
  `Side.south` of `c` excludes `z.2 ≤ -1` on the SAME connection, which leaves `0 ≤ z.2` by integer arithmetic.
- **Route for B.** "One short route uses onGamma_lap_confined, rules out Γᵣ by δ(q★) = 1, obtains the companion attachment in Tᵣ, and transfers its connection to Tᵤ using tile agreement on the whole base component. The attachment cell then witnesses Visit(c), so A gives Shares(c)." "The private helpers at lines 129–219 are proof guides. Reuse public results where available."
  In my reading: `onGamma_lap_confined` at the stage field of the lap `u + ρ` (the lap `u + ρ + 1` starts from
  `lapSymbols` of it: see how `onCompanion_of_onGamma_next` writes the index step) puts q★ on the origin curve of
  the lap `u + ρ` or on a companion attached by it; the first is impossible because the label difference at q★ is
  1 and it is 0 on that curve; the companion gives a cell `x` and a side `w` with `AttachedAt` (so
  `visitCount (lapIter (u + ρ) Parity.blank) x = 1`) and a connection in the tiling of the stage field at `u + ρ`;
  `connection_transfer` carries it to the tiling at `u`; then `x`, `w` witness the right-hand side of TA, and
  `(TA ...).mpr` closes TB. The helpers of `ShortestGap.lean` that this needs (`onCompanion_of_onGamma_next`,
  `component_cell_unvisited`, `component_tile_agree`, `connection_transfer`, and whatever they use) are proved
  again privately in the new module; name the model of each in its docstring and say whether you changed its
  statement or its proof. An alternative proof of the exact statements is acceptable if you say where it departs.
- **What must NOT be proved, stated or suggested.** No module asserts that a pair (u, v) with these hypotheses
  exists, nor that none exists; none asserts Visit(c) or Shares(c) for a pair; none decides on which later origin
  curve q★ lies; none states anything about base anchors, terminal pairs or reachability (the commission:
  "Defer base-anchor and terminal reachability audits.").

**D3 Documentation in the modules.** Each module opens with a docstring that says: new in the M2 milestone of
2026-12-09 on the all-gap visit criterion and the public next-lap sharing; what it formalises (for A, the criterion
of section 4 of `docs/m2_larger_gap_first_contact_shared_curve_audit.md`; for B, the statement that the private
`shares_of_onGamma_succ` of `ShortestGap.lean` proves at the baseline, now under a public name); that it changes no
existing module, definition or theorem statement; what it proves, with the exact times, the half-open footprint,
the tilings, the label difference and both existential statements written out; which hypotheses each theorem has
and which it does not have (no gap hypothesis: the statements hold at every admissible gap); how each proof goes,
step by step, naming the helper of each step, the return index at which each label is read and the tiling in which
each connection holds; what it inherits (name the declarations) and which private helpers of the frozen module it
proves again; that each theorem is CONDITIONAL on its hypotheses and that the module does not assert that such a
pair of returns exists; what stays open or outside (the last note of D2). Each public theorem has a docstring in
plain words. Each private helper has a one-line docstring. End each module with `#print axioms` for its public
theorem. The later source scan rejects, ANYWHERE in a module (docstrings and comments included): the words
`sorry`, `admit`, `axiom` (singular), `native_decide`, `unsafe`, `implemented_by` as whole words, and the
substrings `#eval`, `#reduce`, `#compile`, `run_cmd`, `run_elab`, `run_meta`, `builtin_initialize` and `set_option`
(my reading of lines 114 and 115 of `scripts/plateau_first_contact_visit_count/check_outputs.py`; check it). In the
code (comments and strings removed) it also rejects `@[` and, ANYWHERE as a whole word, every declaration and
command word that its header lists (`instance`, `attribute`, `notation`, `macro`, `syntax`, `elab`, `opaque`,
`partial`, `initialize`, `export`, `def`, `abbrev`, `structure`, `inductive`, `class`, `deriving`, `infix`,
`prefix`, `postfix` and their variants — so none of these words may be used even as a local name); and it expects
each `theorem` at the start of a line, after at most `private`, followed by a name without a dot (a private helper
is named `[A-Za-z][A-Za-z0-9_']*`, a public theorem by its target short name). Check that reading too (the header
of that file, its lines 8 to 34, and its lines 114 to 126). The stripper of that scan does not recognise character
literals: use none.

## Phase 1 — the modules (the only repository change: two new files in one new directory)
0. Preflight, read-only: `date -u`; HEAD; `branch --show-current`; the status per rule 4 (expected 18 lines; among
   them the one line of the record); nothing staged (`diff --cached --name-only`, 0 lines); create `A` and
   `A/private`; `nice -n 19 lake env lean --version`. Log the clock.
1. Read the commission and `OPEN/*` in full; read `REPO/AGENTS.md` in full; read the record and section 4 of the
   paper audit with what it cites of its sections 3 and 5 (rule 8); read the modules that hold the declarations
   listed above, and whatever else you need (named files only; rule 7). Read the actual theorem statements; do not
   rely on the summaries in the audit or in this brief where a repository declaration exists.
2. THE MODULE OF A. Create
   `/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean` and prove
   TA. Compile one process at a time. When it is final:
   `nice -n 19 lake build TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion` with its output kept in
   `A/build_VisitCriterion.txt`; then the final module explicitly,
   `nice -n 19 lake env lean /Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean`,
   output in `A/lean_VisitCriterion.txt`. Record its sha256 in your log before you begin the second module.
3. THE MODULE OF B. Create
   `/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauAllGapSharing/NextLapSharing.lean` and prove
   TB, applying TA. When it is final:
   `nice -n 19 lake build TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing`, output in
   `A/build_NextLapSharing.txt`; then `nice -n 19 lake env lean` on the final file, output in
   `A/lean_NextLapSharing.txt`. If you had to change the first module while working on this one, rebuild it as in
   step 2 under new output names and say so.
4. The repository build `nice -n 19 lake build`, output in `A/build_repository.txt` (start it in the BACKGROUND,
   rule 9; if Lake rebuilds inherited modules, let it finish and say so). The commission:
   "Build each new module explicitly and run the repository build serially on the M2." Record every warning verbatim; the final modules
   compile without warnings.
5. Conformance, by your own run and SEPARATELY WRITTEN (the commission:
   "Write independent Lean contract examples that import both public names and exercise both directions of A and the implication B. Include the prescribed cell from topRight_cell_ne_first_contact and check that the same c and its literal south side appear throughout. Capture elaborated signatures."; I have written a second set of
   my own, which you will not see before yours is frozen): `A/conform.lean` imports
   `TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing` AND
   `TurmiteLean.Highways.PlateauTopRightCell.FirstContact` and, in a namespace of its own, writes the contracts
   FROM THE COMMISSION'S NOTATION — a local `abbrev TopRight (F : List Cell) (c : Cell) : Prop` that is the
   displayed conjunction, local abbreviations for t, F, σₘ, Tₘ and δ, and for the propositions Shares and Visit as
   the commission's section 1 defines them — and contains these `example`s, each closed by the published theorems
   applied to hypotheses, with anonymous-constructor plumbing only:
   (i) A for a prescribed cell `c`: `Shares ↔ Visit`;
   (ii) the forward direction of A as an implication, and the reverse direction of A from a SUPPLIED cell `z` and
   side `s` with the base connection from `⟨c, Side.south⟩` and the positive count (no other hypothesis on them);
   (iii) B for a prescribed cell `c`;
   (iv) THE BINDING EXAMPLE: for odd `u < v`, `BlankReturnDataEq u v` and `FirstSinglePass u v ρ` (no gap
   hypothesis), obtain the cell from `topRight_cell_ne_first_contact` ONCE and prove, for that very cell: its
   top-right conjunction, its one departure, that it differs from every first-contact cell, the label 1 at its
   south side (by `topRight_cell_south_support_side`), A at it, and B at it — the same `c` and the literal
   `⟨c, Side.south⟩` in every conjunct;
   (v) A and B with `FirstSinglePass u v 3` (no lower bound on ρ is assumed);
   (vi) A and B each with a gap hypothesis as an additional, unused hypothesis, once with a strict gap
   `u + ρ + 3 < v` and once with `v = u + ρ + 2`; and each with `BlankReturnDataEq (u + 2) (v + 2)` and with its
   negation as an additional, unused hypothesis (no gap and no slide outcome is assumed);
   (vii) the two propositions of `OPEN/targets_fixed.lean`, generated from that file by script and not retyped,
   as `example : <proposition> := @<name>`.
   Then, for each of the two theorems, `#check @<name>` twice, once plainly and once under
   `set_option pp.proofs true in` (the plain form prints the proof argument of `returnTime` as `⋯`), and
   `#print axioms <name>`. (The star of q★ is not an identifier character.) Run
   `nice -n 19 lake env lean /private/tmp/claude-501/s/287161708042/scratchpad/agv/conform.lean` with the output in
   `A/conform_out.txt`. Allowed dependencies: `propext`, `Classical.choice`, `Quot.sound` only.
6. Inventory by defining module, by your own run (the commission: "Inventory all new proof-module constants, including private and generated declarations, by exact kernel identity, kind and defining module."):
   `A/inventory.lean` imports the module of B and lists, sorted, every constant of the environment whose DEFINING
   MODULE is one of the two new modules (private and generated auxiliary constants included), each with its kind
   (theorem, definition, ...), its module and whether it is private — the technique of
   `scripts/plateau_first_contact_visit_count/KernelAudit.lean`. Output `A/inventory_out.txt`. Report the total,
   the count per module, the public names (exactly two expected: one and one), the kinds, and EVERY constant whose
   name does not lie in the namespace or is generated: the later audit must know them.
7. Scans by script, output `A/scan.txt`: the modules contain none of the tokens of D3's last sentences; list every
   `decide`, `rfl`, `simp`, `omega` call whose goal mentions a numeral index or time of `lapIter`, `visitCount`,
   `returnTime`, `walkFootprint`, `tiling`, `historyParity` or a counter — there should be none (the numerals of
   the statements are the offset 1 added to the variable index `u + ρ`, the visit-count bound 0, the cell
   coordinate bounds 0 and -1 and the parities 0 and 1, which are not concrete indices or times) — each with its
   line and what it proves.
8. State check, read-only: the status per rule 4 (expected 19 lines: the 18 of step 0 and the new directory);
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks diff --stat` (empty: no tracked file changed);
   nothing staged; `shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_agv/tracked.sha256`
   with its output in a file under `A` and the count of lines ending `: OK` (expected 11,095) and of other lines
   (expected 0) in your log.

## Later phases (do NOT start them; each needs my go-ahead)
A focused driver for the new declarations under a new folder of `scripts/` (signatures and the contract examples;
an inventory by defining module with exact kernel identities and dependencies, compared with an independent
inventory from the compiled environment; the source scan), modelled on
`scripts/plateau_first_contact_visit_count/`; the exporter and nanoda check of the full dependency closure from an
isolated final-source snapshot with the valid, ill-typed, forbidden-dependency and public-target proof-body
mutation controls (run by the session; you run no build while it runs); ONE run each of the six inherited drivers
and of the new one, serially, each into a genuinely fresh destination, with the 39 inherited outputs compared byte
for byte against their baseline blobs; then the report (with the commission's two wording corrections) and the
evidence, each text read adversarially by the other party before anything is placed; ONE local commit of explicit
paths. Keep your logs so that each file's maker can be named.

## Hand-back 1 (through your final message; concise; findings as TEXT here, in no file)
First line `PHASE 1 COMPLETE: both modules compiled; nothing staged` or `STOPPED: ...`. Then, each on its own: each
module (lines, bytes, sha256, its import list); what compiled, with times and every warning; the repository build's
last line; conformance (the examples of step 5, all accepted or which not; the `#check` outputs verbatim); the
dependencies printed by `#print axioms` for each theorem; the inventory (total, per module, the two public names,
every private helper with its statement in one line, every generated constant, every constant outside the
namespace); for A, WHERE (module lines, helper names) each step of the commission's route is carried out — the
label 1 at q★, its transport along the base connection, the side on the origin curve of the lap `u + ρ`, the label
0 there, the mask, `mask_positive_iff_singlePass`, the row — AT WHICH RETURN INDEX EACH LABEL IS READ AND IN WHICH
TILING EACH CONNECTION HOLDS, and the exact statement of the pointwise lemma; for B, WHERE each step is carried
out (confinement, the exclusion of the origin curve of the lap `u + ρ`, the attachment, the transfer of the
connection with the direction of each connection, the application of TA), which private helpers of
`ShortestGap.lean` you proved again and whether you changed them, and whether any helper takes a gap hypothesis
(none should); where a proof departs from the commission's route, and why; every use listed by the scan of step 7;
anything of a target not achieved exactly as fixed, with the first missing implication as a Lean proposition and
the strongest checked result; any design objection (D1 and D2 above all: two modules in a new directory, the
absence of definitions for Shares and Visit, and whether you read the inherited drivers as I do); any note of this
brief that is wrong; anything in the commission that this brief gets wrong; every failure, rerun, breach and
harness display with its clock reading — count your messages with more than one tool call, your commands with a
relative repository path and your commands with a second `cd` before you write `none`; whether your context was
compacted, with the clock reading you logged; what you did NOT do.
