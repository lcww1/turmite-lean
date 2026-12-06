# Brief — M2: lower-row separation and the equality case v = u + ρ + 2 (branch `lean/m2-lower-row-separation-equality-case-2026-12-06`): Phase 1 (the Lean module)

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_lrs.txt` (53 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of an
existing Lean source, definition or theorem statement, a change of a verifier or of one of its drivers, a change of
the default branch, or any network use.

The commission has no gate item (it names nothing that would have to be supplied with it). Its baseline is verified
(below). It asks for three things: one Lean result (its section 1), one paper corollary (its section 2) and two
replacement passages (its section 3). THIS PHASE IS THE LEAN RESULT ONLY. Do not draft, outline or reason out the
paper corollary or the replacement passages now: a later phase will ask you for them from the sources alone.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (the only writable project tree; the branch is created; HEAD is
  `487ffcd11f38bab625d25d65bd7c666d5d6701fd`, the commission's baseline; its one parent is
  `7a95453df0f53d9198a1a13a4c63502d37d3c60f`; `lean-toolchain` is `leanprover/lean4:v4.34.1`).
- `SP` = `/private/tmp/claude-501/s/287161708042/scratchpad`
- `A` = `SP/lrs` (YOUR scratch; it does not exist yet: create it, and `A/private` in it). `OPEN` =
  `SP/lrs_inputs_open` (read-only: this brief; `commission_lrs.txt`, the author's 53 lines extracted by script from
  the session record, sha256 `8d37eba13a7b9fcf3960ff58994a81fca9d30da922db25331bee61bc16170bdd`; `targets_fixed.lean`
  (50 lines) with its output `targets_fixed_out.txt` (21 lines); `lean_files_no_replay.txt`, the 332 tracked Lean
  files outside the six closed modules: the root `TurmiteLean.lean` and 331 files under `TurmiteLean/`).
- `B` = `SP/baseline_lrs` (read-only hash lists taken before any work). In this phase you use ONE of its files:
  `tracked.sha256` (9,510 files). You do not open its other files.
- Every other folder under `SP` is mine: do not list, read or write there (`SP/review_lrs`, the folders of earlier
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
3. `python3 -I` only. Your own scripts may read, compare, hash, count, search and write under `A` (and the one new
   file this brief names under `REPO`). They start no other process. They do TEXT processing only: no script of
   yours computes a lap, a stage, a walk, a footprint, a tiling, a curve or any other object of the turmite.
4. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean ...`, written out in full (never by another path to the
   git program), with `--no-optional-locks` directly after the repository path for `status` and every `diff`. Git is
   READ-ONLY in this phase and in every later phase except the two writing commands that the commit phase will name:
   `status --porcelain`, `diff`, `diff-tree`, `log`, `ls-files`, `ls-tree -r`, `rev-parse`, `rev-list`, `cat-file`,
   `show`, `hash-object` WITHOUT `-w`, `branch --show-current`, `branch -r --contains`. No add, commit, stash,
   switch, checkout, restore, reset, clean, branch change, config, tag, check-ignore, write-tree. Never an e-mail
   placeholder (`%ae`, `%ce`, `%aE`, `%cE`) or a bare `--format=fuller`. Pathspecs given to git are absolute paths
   too. The status is taken as
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks status --porcelain > A/private/<name>.txt` (with
   `A` written out); you then log its line count and display ONLY the lines that match `TurmiteLean/`, `scripts/`
   or `m2_lower_row` (a `/usr/bin/grep -E` over that file).
5. NO NETWORK: no ssh, scp, rsync, curl, wget, git fetch/pull/push/clone, no package installs, no toolchain download.
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd,
   git, find, write (the commission: "Keep Turmites and vant-hunts read-only."; nothing in this milestone needs
   them). `REPO/AGENTS.md` names three manuscripts in those trees as mathematical references: this milestone's
   specification is in `REPO` (rule 8), so you do not open them.
7. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them. NEVER a wildcard or a directory in any content command
   (grep, sed, cat, wc, head, awk, a Python walk) over `TurmiteLean/` or one of its folders: name files one by one,
   taking names from `OPEN/lean_files_no_replay.txt`. Read an inherited Lean file with the Read tool; a search is a
   `/usr/bin/grep -n` over ONE named file per command. Importing a module whose import chain passes through a closed
   module is fine (Lean loads the compiled file; nobody reads the source).
8. In `REPO` outside the Lean sources you read IN THIS PHASE exactly these files, each by its full name, with no
   listing or search of any folder: `AGENTS.md` (99 lines, in full, step 1; the commission: "Read AGENTS.md."); under
   `docs`: `m2_lower_row_separation_equality_case_instruction_verbatim.md` (the commission's record, 62 lines);
   `m2_top_right_first_contact_shared_base_curve_audit.md` (88 lines; the commission: "The source for this commission
   is docs/m2_top_right_first_contact_shared_base_curve_audit.md." — for this phase its section 3, items S1 to S3,
   is the paper argument that the Lean result checks). Under `scripts`: `plateau_top_right_cell/KernelAudit.lean`
   (the inventory technique, step 4) and `plateau_top_right_cell/check_outputs.py` (its header and its token lists,
   which a later source scan of your module will apply). Nothing inside any `REPO/docs/*_evidence` folder or any
   other folder under `REPO/docs` is opened, listed or searched, and no search list is built from a git filter that
   can reach `docs/`. All these files are FROZEN: read, never changed. Nothing under `/Users/liamwelsh/.codex/` or
   `~/.claude` is read, listed, written or executed by you; nothing under the harness's `tasks/` or `tool-results/`
   folders is opened.
9. Lean and Lake: run them only with the repository as working directory; check `lake env lean --version` once and
   log it (expected: version 4.34.1). No toolchain or dependency change, no `lake update`, no `lake clean`, no
   `elan` command. ONE build or checker process at a time, ALWAYS as `nice -n 19 ...`; never start a second while
   one runs (my rule; the commission asks for serial runs of the inherited scripts). A run that may take longer than
   about two minutes is started with the Bash tool's BACKGROUND option, its output redirected by the command itself
   into a file under `A`, with a line holding the exit status and `date -u` written by the same command line when it
   ends; between such a launch and the harness's completion notice: NO Bash command at all (text work with Write,
   Edit and Read on your own files is allowed). In this phase you run ONLY: `lake env lean --version`,
   `lake build TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell`, `lake env lean <one file>` and, once at
   the end, the repository build `lake build`. You do NOT run `scripts/verify_parity.sh`, another verifier script,
   an exporter or nanoda.
10. The commission's exclusions, to the letter. No `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`,
    `implemented_by`. "No stage evaluation anywhere, including scratch, #eval or #reduce. No empirical runs,
    trajectory replay, simulation, Golly, M5 work or Addendum 4." So: no `#eval`, no `#reduce`, scratch probes
    included; all reasoning symbolic, at the VARIABLE return indices u, v, ρ. No module, probe or scratch
    calculation constructs or evaluates a concrete stage — no `decide`, `rfl`, `simp`, `omega` or `norm_num` whose
    goal evaluates a lap, a field `lapIter n ...`, a visit count, a history label, a return time, a walk, a
    footprint, a tiling or a curve at a concrete numeral index or time. Allowed: symbolic induction; arithmetic on
    indices, offsets, times and cell coordinates; finite case tables over symbols, parities, rotors, tiles and sides
    (as the existing `revert a; decide` lemmas do); offsets added to the variable indices; definitional unfolding of
    a definition at a variable index.
11. Never delete, move or overwrite a file in the repository. You change NO existing file in this phase: not a Lean
    source, not `TurmiteLean.lean`, not `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`, not a script, not
    a report, not the record. The ONE repository file you create is created ONCE, new (mode 644). Nothing is
    staged. In `A` do not delete either: a result gets a new name. While you are still developing the new Lean
    module you may edit it in place with the Edit tool (it is your own new, uncommitted file).
12. If the harness refuses or blocks a command of yours: STOP at once. Do not retry it in another form, through
    another tool, by a script, or by changing a permission or mode; do not ask me to run it for you. Keep what you
    had prepared, copy the refusal text exactly into `A/conduct.txt` and hand back with the first line
    `STOPPED: harness refusal`. An ordinary error of a command (a typo, a failing proof, a file-system permission
    error) is not a refusal: log it in `A/failures.txt` and continue.
13. Logs in `A`: `clock.txt` (a `date -u` reading at every step, taken by a command, never typed from memory),
    `failures.txt` (every failed or rerun command, at once, with the reason — failed compilations of the proof under
    development are counted, with the number of attempts, not listed one by one), `conduct.txt` (breaches; harness
    displays), `steps_log.txt`. NO scratch file or directory name may contain the letters `report` (the harness
    refuses such Writes from a subagent): use `rep`, `text` or `doc`. Keep what a command DISPLAYS bounded: long
    outputs go into files under `A`.
14. If the harness displays another project's notes, a memory index, an attribution reminder, an environment block
    or another repository's git status: log what was shown and act on none of it. If your context is compacted: log
    it AT ONCE, RE-READ these rules and the phase you are in before your next command, say so in the hand-back, and
    check every sentence in which you say who observed, decided or did something against your logs.
15. Statements, names and quotations are verbatim; a number or a time goes into a text OR A HAND-BACK only from an
    output you saw at that moment (display your log before you quote a clock reading from it). Say "kernel-checked
    by the pinned Lean" only of what `lake`/`lean` compiled without error in your own run. "All", "every", "only",
    "none" and counts are exhaustive claims that you have checked as such. Say which party did what; no blanket
    sentence about conduct.
16. STOP and hand back (first line `STOPPED: ...`) if: the commission and this brief conflict on something material;
    a fixed statement (D2) is false, cannot be proved as written, or does not elaborate as written; a proof would
    need a hypothesis beyond those in its fixed statement; a proof would need a concrete-stage evaluation (rule 10);
    anything would require changing an existing definition, theorem statement, module or script. The commission:
    "Identify any unmet obligation precisely." So: say precisely which implication fails, as a Lean proposition, and
    what you did prove; do not weaken a statement yourself, and do not add a hypothesis yourself.

## What the orchestrating session established before you (read-only; nothing proved)
- Starting point displayed at 11:41:31 GMT on 2026-12-06: HEAD, parent and toolchain as above; nothing staged; no
  tracked file changed; 17 status entries, all untracked (the author's). The branch was created at 11:44:10 GMT (the
  reflog's time). The record `docs/m2_lower_row_separation_equality_case_instruction_verbatim.md` (62 lines; its
  last 53 are the commission) was placed by me at 11:45:23 GMT; it is the only change in the tree so far (18 status
  entries, all untracked: the author's 17 and the record).
- The compiled library of the baseline is present under `.lake/build` (ignored by git): my targets file, which
  imports `TurmiteLean.Highways.PlateauFirstContact.Bounds`, `TurmiteLean.Parity.SymmetricPair`,
  `TurmiteLean.Parity.BoundedReturns` and `TurmiteLean.Parity.NonRepetition`, elaborated against it.
- WHERE THE MODULE GOES, and why (my reading; tell me if you read the scripts differently). The existing public
  theorem lives in `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean`. The inherited driver
  `scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` compiles and scans EVERY `.lean` file of that
  directory; its source scan refuses a public theorem whose name is not `topRight_cell_ne_first_contact`
  (`check_outputs.py`, the function `first_hit`), and its check W8 refuses a module file of the directory that is
  the defining module of no audited declaration. The commission requires that driver to run unchanged on the final
  tree with its five outputs byte-identical to the baseline blobs, and the commit is additions-only. A new module
  in that directory would make the inherited driver fail. So the new module goes into a NEW directory beside it,
  `TurmiteLean/Highways/PlateauLowerRowSeparation/`, as in the two earlier Lean milestones, whose commissions used
  the same words for it (the mask-arcs milestone: "Place the proofs in a fresh sibling module or module tree,
  outside the previously audited defining modules."; the top-right-cell milestone: "Use a fresh sibling module and
  new paths"). The root
  `TurmiteLean.lean` imports no `Highways` module; `scripts/verify_parity.sh` reads `TurmiteLean/Highways/*.lean`
  without recursion and the four directories `Plateau`, `PlateauSeparation`, `PlateauFirstContact` and
  `PlateauTerminalSliding` by name (my reading of its lines 333 to 427), and the two focused drivers read their own
  directories `PlateauSlideFailure` and `PlateauTopRightCell`; so the new directory is outside every inherited scan.
- `OPEN/targets_fixed.lean` states the targets T1 and T2 of D2 as propositions under `#check`; it defines nothing. I
  ran it once (`nice -n 19 lake env lean`, 11:48:48 to 11:48:51 GMT, exit 0, no line with error, warning or sorry;
  output `OPEN/targets_fixed_out.txt`): both statements ELABORATE against the baseline sources. Nothing in it is
  proved, and I have not tried to prove any of it in Lean.
- The declarations that the commission names or that the statements use, as my search of this round found them
  (file and line of the declaration's first line; check each before you rely on it; I have read statements, NOT
  proofs, except where said):
  - `TurmiteLean/Parity/ReflectionReturns.lean`: `blank_returns_classification` (162; its fourth conjunct is the
    `MeetsLine` clause). `TurmiteLean/Parity/SymmetricPair.lean`: `aboveLine_reflect` (65),
    `aboveLine_iff_of_connected_not_meetsLine` (92), `not_connected_reflect_of_not_meetsLine` (105).
    `TurmiteLean/Parity/AxisEdges.lean`: `OnMirrorLine` (56), `AboveLine` (219).
    `TurmiteLean/Parity/AxisIncidence.lean`: `MeetsLine` (48).
  - `TurmiteLean/TilingConnectivity.lean`: `CurveConnected` (17), `curve_equivalence` (18).
    `TurmiteLean/AlternatingGraph.lean`: `connected_symm` (63).
  - `TurmiteLean/Highways/PlateauSeparation/Shadow.lean`: `labelDifference` (51), `returnMask` (55); its lines 59 to
    62 show how the three hypotheses of the classification are obtained from `BlankReturnDataEq`.
    `TurmiteLean/Parity/ReturnDataBridge.lean`: `BlankReturnDataEq` (57), `blankReturnDataEq_iff` (64).
    `TurmiteLean/Parity/AdmissibleChange.lean`: `changeMask` (78).
  - `TurmiteLean/Highways/PlateauFirstContact/Contact.lean`: `SinglePass` (52), `FirstSinglePass` (57).
    `.../Bounds.lean`: `parity_eq_one_of_ne` (54), `parity_one_ne_zero` (62).
  - `TurmiteLean/Parity/NonRepetition.lean`: `walkFootprint` (58), `mem_walkFootprint` (62),
    `cell_mem_walkFootprint` (73). `TurmiteLean/Parity/Returns.lean`: `returnTime` (87), `atOrigin_W_returnTime`
    (225). `TurmiteLean/Parity/BoundedReturns.lean`: `returnTime_lt_of_lt` (72). `TurmiteLean/Parity/Walker.lean`:
    `AtOrigin` (81).
  - `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` (284 lines, read in full by me):
    `topRight_cell_ne_first_contact` (262); its private `singlePass_later_lap` shows, at lines 202 to 207, how the
    mask conjunct of `SinglePass` yields a side with label difference 1; its line 157 shows the use of
    `returnTime_lt_of_lt`, its lines 158 to 161 the use of `atOrigin_W_returnTime`.

## Design decisions (mine; if your analysis shows one is wrong, say so with evidence — do not deviate silently)
**D1 Destination.** A new directory `REPO/TurmiteLean/Highways/PlateauLowerRowSeparation/` with exactly ONE module,
`TopRightCell.lean`, in namespace `TurmiteLean.Highways.PlateauLowerRowSeparation` (EVERY new declaration, helpers
included, lives in this namespace, so that the later inventory by defining module can recognise it). The reason is
given above. The module imports the existing modules it needs and nothing more (it need not import
`PlateauTopRightCell.FirstContact`: neither target uses a declaration of that module). `TurmiteLean.lean`, every
existing module, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` stay unchanged; no aggregator module.

**D2 The fixed statements and the public surface.** `OPEN/targets_fixed.lean` is the specification. Prove its two
`#check`ed propositions as the theorems

    topRight_cell_not_connected_lower_support        (T1)
    singlePass_support_side                          (T2)

each with the proposition's binders and hypotheses as arguments in the same order and with the bound names of the
file in the conclusion, so that `@topRight_cell_not_connected_lower_support` and `@singlePass_support_side` have
exactly the checked propositions as their types. For T1: `(u v : Nat)`, `u % 2 = 1`, `v % 2 = 1`, `u < v`,
`BlankReturnDataEq u v`, `(c : Cell)`, the top-right conjunction for `c` (bound name `d`), `(y : Cell)`,
`y.2 ≤ -1`, `(b : Side)`, `labelDifference u v ⟨y, b⟩ = 1`, `(s : Side)`. For T2: `(u v ρ : Nat)`, `(y : Cell)`,
`SinglePass u v ρ y`, conclusion `∃ b : Side, labelDifference u v ⟨y, b⟩ = 1`. Write `Parity.blank` where the file
does, and the two times as `returnTime Parity.blank blank_blockAligned.finiteRotorSupport u` and `... v`, in full,
in the statement.

These two are the ONLY public declarations of the module. Every helper is a `private theorem`. The module contains
NO `def`, `abbrev`, `instance`, `structure`, `notation`, `macro`, `syntax`, `attribute` or `set_option` command (each
would add declarations to the inventory or is rejected by the later scan); if you cannot do without one, do not
decide alone: tell me which, why, and what you propose.

Notes on the specification (mine; check each, and tell me if one is wrong):
- The commission's contract (its section 1) is an existential statement with four conjuncts about ONE cell c★. Its
  first three conjuncts are the existing public theorem `topRight_cell_ne_first_contact`. The commission: "Publish a
  theorem which, together with the existing public topRight_cell_ne_first_contact, proves the following contract."
  and "Choose c★ once, before y, b and s. A public theorem for a prescribed top-right cell is equally suitable." T1
  is that theorem for a PRESCRIBED top-right cell: applied to the witness of the existing theorem, it gives the
  fourth conjunct for the same cell (step 3 checks exactly this).
- T1 is STRONGER than the fourth conjunct: it has no hypothesis `SinglePass u v ρ y` and no `FirstSinglePass u v ρ`,
  hence no ρ at all; it holds for every half-edge `⟨y, b⟩` with label difference 1 in a row ≤ −1. The commission:
  "The proof applies uniformly in ρ, including ρ = 4, and requires no failed slide or support hypothesis at c★."
  Add neither `4 ≤ ρ`, nor `¬ BlankReturnDataEq (u + 2) (v + 2)`, nor a hypothesis on a side of `c`.
- T1 quantifies over EVERY side `b` of `y` with label difference 1 and EVERY side `s` of `c` (the commission: "Use
  every support side b at y and every side s at c★."). Its row hypothesis `y.2 ≤ -1` includes the row −1, and it has
  no hypothesis on the row of `c`, so the row 0 is included (the commission: "Include rows y.2 = −1 and c★.2 = 0.").
- T1's hypothesis on `c` is the whole top-right conjunction, written as the existing theorem writes it. By the
  commission's route only its row maximum is needed ("The row maximum then gives 0 ≤ c★.2."). If your proof uses
  only that conjunct, say so in the hand-back and in the module's docstring; do not change the statement.
- T2 is the commission's "Show how SinglePass supplies some support side at y from its mask conjunct." It makes the
  quantifier over `b` in the contract inhabited for every first-contact cell. It needs no hypothesis on `u`, `v`
  (my expectation: `hy.1`, the mask conjunct, is by definition an inequality of the label differences at the two
  entry sides, and `parity_eq_one_of_ne` gives a side — the lines 202 to 207 of `FirstContact.lean`).
- **Follow the commission's proof route for T1 (its section 1, last paragraph) step by step; where you depart from
  it, say where and why.** In my reading: (a) the fourth conjunct of `blank_returns_classification` (obtained as in
  `Shadow.lean`, lines 59 to 62) at `⟨y, b⟩`, with `labelDifference u v ⟨y, b⟩ = 1` and `parity_one_ne_zero`, gives
  `¬ MeetsLine (tiling (lapIter u Parity.blank)) ⟨y, b⟩`; (b) `aboveLine_iff_of_connected_not_meetsLine`, "orienting
  the connection from that half-edge" (the connection in the statement runs from `⟨c, s⟩` to `⟨y, b⟩`, so it is
  turned round by the symmetry of `CurveConnected`), gives `AboveLine ⟨c, s⟩ ↔ AboveLine ⟨y, b⟩`, where "AboveLine
  reads 0 ≤ p.cell.2"; (c) "(0,0) ∈ F by taking the time t(u), using returnTime_lt_of_lt, atOrigin_W_returnTime and
  cell_mem_walkFootprint"; (d) "The row maximum then gives 0 ≤ c★.2."; (e) `0 ≤ y.2` contradicts `y.2 ≤ -1`. The
  commission: "These facts suffice for the contradiction. The earlier paper identification of c★’s support arc is
  unnecessary here."
- **What must NOT be proved, stated or suggested.** The module states nothing about a first-contact cell in a row
  ≥ 0, about a shared curve, about the support arc of `c`, about a lap after `u + ρ`, about base anchors, terminal
  pairs, the offset-3 companion cell or reachability; it does not formalise the commission's section 2 (the
  corollary is "in the report only"); whether a pair (u, v) with the hypotheses exists is not asserted.

**D3 Documentation in the module.** The module opens with a docstring that says: new in the M2 milestone of
2026-12-06; it formalises the lower-row separation of section 3 (items S1 to S3) of
`docs/m2_top_right_first_contact_shared_base_curve_audit.md`; it changes no existing module, definition or theorem
statement; what it proves, with the exact times, the half-open footprint, the tiling and the label difference
written out; which hypotheses each theorem has and which it does not have; what it inherits (name the
declarations); that T1 is CONDITIONAL on its hypotheses and that the module does not assert that such a pair of
returns exists; how T1 and the existing `topRight_cell_ne_first_contact` together give the commission's contract;
what stays open or outside (the items of the last note of D2). Each public theorem has a docstring in plain words.
Each private helper has a one-line docstring. End the module with `#print axioms` for each of the two public
theorems (as `FirstContact.lean` does for its one). The later source scan rejects, ANYWHERE in the module
(docstrings and comments included): the words `sorry`, `admit`, `axiom` (singular), `native_decide`, `unsafe`,
`implemented_by` as whole words, and the substrings `#eval`, `#reduce`, `#compile`, `run_cmd`, `run_elab`,
`run_meta`, `builtin_initialize` and `set_option` (my reading of line 108 of
`scripts/plateau_top_right_cell/check_outputs.py`; check it). In the code (comments and strings removed) it also
rejects `@[` and every declaration word of its line 112 list other than `theorem`, and it expects each `theorem`
at the start of a line, after at most `private`.

## Phase 1 — the module (the only repository change: one new file in one new directory)
0. Preflight, read-only: `date -u`; HEAD; `branch --show-current`; the status per rule 4 (expected 18 lines; among
   them the one line of the record); nothing staged (`diff --cached --name-only`, 0 lines); create `A` and
   `A/private`; `nice -n 19 lake env lean --version`. Log the clock.
1. Read the commission and `OPEN/*` in full; read `REPO/AGENTS.md` in full; read the record and the parent audit
   (rule 8); read the modules that hold the declarations listed above, and whatever else you need (named files only;
   rule 7). Read the actual theorem statements; do not rely on the summaries in the audit or in this brief where a
   repository declaration exists.
2. Create `/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean`
   and prove D2. Compile one process at a time. When it is final:
   `nice -n 19 lake build TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` with its output kept in
   `A/build_TopRightCell.txt`; then the final module explicitly,
   `nice -n 19 lake env lean /Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean`,
   output in `A/lean_TopRightCell.txt`; then the repository build `nice -n 19 lake build`, output in
   `A/build_repository.txt` (start it in the BACKGROUND, rule 9; if Lake rebuilds inherited modules, let it finish
   and say so). Record every warning verbatim; the final module compiles without warnings.
3. Conformance, by your own run and SEPARATELY WRITTEN (the commission: "Check the whole contract in an
   independently written Lean example."; I write a second one of my own, which you will not see before yours is
   frozen): `A/conform.lean` imports your module AND `TurmiteLean.Highways.PlateauTopRightCell.FirstContact` and, in
   a namespace of its own, writes the contract FROM THE COMMISSION'S NOTATION — a local
   `abbrev TopRight (F : List Cell) (c : Cell) : Prop` that is the displayed predicate, local abbreviations for t,
   F, T_u and δ as the commission's section 1 defines them — and contains these `example`s, each closed by the two
   published theorems (the existing one and T1; T2 where named) applied to hypotheses, with anonymous-constructor
   plumbing and index arithmetic only: (i) THE WHOLE CONTRACT, the displayed four-conjunct existential, for odd
   `u < v`, `BlankReturnDataEq u v` and `FirstSinglePass u v ρ`, with the cell chosen once; (ii) the same with
   `FirstSinglePass u v 4` ("including ρ = 4"); (iii) the boundary rows: T1's conclusion for a `y` with
   `y.2 = -1` and a top-right `c` with `c.2 = 0`; (iv) T2, and its combination with T1: for the cell of the
   contract and every `y` with `SinglePass u v ρ y` and `y.2 ≤ -1` there is a side `b` with label difference 1 such
   that no side of the cell is connected to `⟨y, b⟩`; (v) the two propositions of `OPEN/targets_fixed.lean`,
   generated from that file by script and not retyped, as
   `example : <proposition> := @topRight_cell_not_connected_lower_support` and
   `example : <proposition> := @singlePass_support_side`. Then, for each of the two theorems, `#check @<name>`
   twice, once plainly and once under `set_option pp.proofs true in` (the plain form prints the proof argument of
   `returnTime` as `⋯`), and `#print axioms <name>`. (The star of c★ is not an identifier character: write `c`.)
   Run `nice -n 19 lake env lean /private/tmp/claude-501/s/287161708042/scratchpad/lrs/conform.lean` with the
   output in `A/conform_out.txt`. Allowed dependencies: `propext`, `Classical.choice`, `Quot.sound` only.
4. Inventory by defining module, by your own run: `A/inventory.lean` imports the module and lists, sorted, every
   constant of the environment whose DEFINING MODULE is the new module (private and generated auxiliary constants
   included), each with its kind (theorem, definition, ...), its module and whether it is private — the technique of
   `scripts/plateau_top_right_cell/KernelAudit.lean`. Output `A/inventory_out.txt`. Report the total, the public
   names (exactly two expected), the kinds, and EVERY constant whose name does not lie in the namespace: the later
   audit must know them.
5. Scans by script, output `A/scan.txt`: the module contains none of the tokens of D3's last two sentences; list
   every `decide`, `rfl`, `simp`, `omega` call whose goal mentions a numeral index or time of `lapIter`,
   `visitCount`, `returnTime`, `walkFootprint`, `tiling` or `historyParity` — there should be none (the numerals of
   the statement are the cell coordinates 0 and −1 and the parities 0 and 1, which are not indices or times) — each
   with its line and what it proves.
6. State check, read-only: the status per rule 4 (expected 19 lines: the 18 of step 0 and the new directory);
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks diff --stat` (empty: no tracked file changed);
   nothing staged; `shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_lrs/tracked.sha256`
   with its output in a file under `A` and the count of lines ending `: OK` (expected 9,510) and of other lines
   (expected 0) in your log.

## Later phases (do NOT start them; each needs my go-ahead)
The paper corollary (the commission's section 2) and the two replacement passages (its section 3), which you will
write from the sources before you see any note of mine; a separate focused driver for the new declarations under a
new folder of `scripts/` (signatures; an inventory by defining module with exact kernel identities and dependencies;
the source scan), modelled on `scripts/plateau_top_right_cell/`; the focused exporter and nanoda check from an
isolated final-source snapshot (run by the session; you run no build while it runs); ONE run each of
`scripts/verify_parity.sh`, of `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`, of
`scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` and of the new driver, serially, each into a
genuinely fresh destination, with the inherited outputs compared byte for byte against their baseline blobs; then
the report and the evidence, each text read adversarially by the other party before anything is placed; ONE local
commit of explicit paths. Keep your logs so that each file's maker can be named.

## Hand-back 1 (through your final message; concise)
First line `PHASE 1 COMPLETE: the module compiled; nothing staged` or `STOPPED: ...`. Then, each on its own: the
module (lines, bytes, sha256, its import list); what compiled, with times and every warning; the repository build's
last line; conformance (the examples of step 3, all accepted or which not; the `#check` outputs verbatim); the
dependencies printed by `#print axioms` for each theorem; the inventory (total, the two public names, every private
helper with its statement in one line, every generated constant, every constant outside the namespace); for T1,
WHERE (module lines) each of the route's steps (a) to (e) is carried out, which conjunct of the top-right hypothesis
the proof uses, and where (0, 0) is shown to lie in the footprint; where a proof departs from the commission's
route, and why; every use listed by the scan of step 5; anything of a target not achieved exactly as fixed, with the
first failing implication as a Lean proposition; any design objection (D1 above all: say whether you read the
inherited driver as I do); any note of this brief that is wrong; anything in the commission that this brief gets
wrong; every failure, rerun, breach and harness display with its clock reading — count your messages with more than
one tool call, your commands with a relative repository path and your commands with a second `cd` before you write
"none"; what you did NOT do.
