# Brief — M2: the south support side of c★ and a shared base curve at v = u + ρ + 2 (branch `lean/m2-south-support-side-shared-base-curve-2026-12-06`): Phase 1 (the two Lean modules)

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_ssc.txt` (62 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of an
existing Lean source, definition or theorem statement, a change of a verifier or of one of its drivers, a change of
the default branch, or any network use.

The commission asks for two public Lean theorems (its section 1, contracts A and B), their verification, a proof
report and one additions-only local commit. THIS PHASE IS THE TWO LEAN MODULES ONLY: A first, then B, which applies
A. Do not draft the report now, and write no driver.

The commission's first paragraph reports an independent review (it "accepts the lower-row theorem at
1084a422924579ab3e9b03bb0c242cd0d50d0721" and "also traces the paper proof of δ⟨c★, south⟩ = 1 without slide
failure"). Neither of us has that review's text: we have these two sentences. A paper trace is not a kernel check;
contract A is to be PROVED here.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (the only writable project tree; the branch is created; HEAD is
  `1084a422924579ab3e9b03bb0c242cd0d50d0721`, the commission's baseline; its one parent is
  `487ffcd11f38bab625d25d65bd7c666d5d6701fd`; `lean-toolchain` is `leanprover/lean4:v4.34.1`).
- `SP` = `/private/tmp/claude-501/s/287161708042/scratchpad`
- `A` = `SP/ssc` (YOUR scratch; it does not exist yet: create it, and `A/private` in it). `OPEN` =
  `SP/ssc_inputs_open` (read-only: this brief; `commission_ssc.txt`, the author's 62 lines extracted by script from
  the session record, sha256 `ca31e779f775182c8c3b70f9fba04ae1be29959cf01829dd1fb66149b6527369`; `targets_fixed.lean`
  (63 lines) with its output `targets_fixed_out.txt` (35 lines); `lean_files_no_replay.txt`, the 333 tracked Lean
  files outside the six closed modules: the root `TurmiteLean.lean` and 332 files under `TurmiteLean/`).
- `B` = `SP/baseline_ssc` (read-only hash lists taken before any work). In this phase you use ONE of its files:
  `tracked.sha256` (9,982 files). You do not open its other files.
- Every other folder under `SP` is mine: do not list, read or write there (`SP/review_ssc`, the folders of earlier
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
   or `m2_south_support` (a `/usr/bin/grep -E` over that file).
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
   `docs`: `m2_south_support_side_shared_base_curve_instruction_verbatim.md` (the commission's record, 73 lines);
   `m2_lower_row_separation_equality_case_report.md` (720 lines; the commission: "The proof guide is
   docs/m2_lower_row_separation_equality_case_report.md §5, especially the premise left open at lines 262–287." —
   its section 5 is lines 196 to 386); `m2_rho_ge_four_reachability_anchor_audit.md` (78 lines; the commission:
   "The geometry is set out at docs/m2_rho_ge_four_reachability_anchor_audit.md:37."); and, because step 0 of the
   guide cites its section 1, `m2_rho_ge_four_audit_corrections_note.md` (78 lines). Under `scripts`:
   `plateau_lower_row_separation/KernelAudit.lean` (81 lines; the inventory technique, step 6) and
   `plateau_lower_row_separation/check_outputs.py` (527 lines; its header and its token lists, which a later source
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
   you run ONLY: `lake env lean --version`, `lake build TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide`,
   `lake build TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve`, `lake env lean <one file>` and, once
   at the end, the repository build `lake build`. You do NOT run `scripts/verify_parity.sh`, another verifier
   script, an exporter or nanoda.
10. The commission's exclusions, to the letter. No `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`,
    `implemented_by`. "No stage evaluation anywhere, including scratch, #eval or #reduce. No trajectory replay,
    empirical runs, simulation, Golly, M5 work or Addendum 4." So: no `#eval`, no `#reduce`, scratch probes
    included; all reasoning symbolic, at the VARIABLE return indices u, v, ρ. No module, probe or scratch
    calculation constructs or evaluates a concrete stage — no `decide`, `rfl`, `simp`, `omega` or `norm_num` whose
    goal evaluates a lap, a field `lapIter n ...`, a visit count, a history label, a counter, a return time, a walk,
    a footprint, a tiling or a curve at a concrete numeral index or time. Allowed: symbolic induction; arithmetic on
    indices, offsets, times and cell coordinates; finite case tables over symbols, parities, rotors, tiles and sides
    (as the existing `cases t <;> cases s <;> decide` lemmas do); offsets added to the variable indices;
    definitional unfolding of a definition at a variable index.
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
    "If a contract remains open, state the precise missing proposition and the strongest checked result." So: say
    precisely which implication is missing, as a Lean proposition, and what you did prove (leave the proved part in
    the module, compiling); do not weaken a statement yourself, and do not add a hypothesis yourself. If A is proved
    and B is not, that is a hand-back of this kind, not a failure to hide.

## What the orchestrating session established before you (read-only; nothing proved)
- Starting point displayed at 22:43:44 GMT on 2026-12-06: HEAD, parent and toolchain as above; nothing staged; no
  tracked file changed; 17 status entries, all untracked (the author's); 9,982 tracked paths. The branch was created
  at 22:47:47 GMT (the reflog's time). The record
  `docs/m2_south_support_side_shared_base_curve_instruction_verbatim.md` (73 lines; its last 62 are the commission)
  was placed by me at 22:49:42 GMT; it is the only change in the tree so far (18 status entries, all untracked: the
  author's 17 and the record).
- The compiled library of the baseline is present under `.lake/build` (ignored by git): my targets file, which
  imports `TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell`, elaborated against it.
- WHERE THE MODULES GO, and why (my reading; tell me if you read the scripts differently). The inherited focused
  driver `scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh` compiles every `.lean` file
  of `TurmiteLean/Highways/PlateauLowerRowSeparation` (its line 491); its checker fixes the two target names of that
  directory (`check_outputs.py`, line 98) and its check W8 refuses a module file of the directory that is the
  defining module of no audited declaration (lines 413 to 428). The commission has that driver, and the three other
  inherited drivers, run on the final tree and their standard outputs compared byte for byte with the baseline
  blobs, and the commit is additions-only. So the new modules go into a NEW directory beside the others,
  `TurmiteLean/Highways/PlateauSouthSupportSide/` (the commission: "Use fresh sibling module paths"). The root
  `TurmiteLean.lean` imports no `Highways` module; `scripts/verify_parity.sh` reads `TurmiteLean/Highways/*.lean`
  without recursion and the four directories `Plateau`, `PlateauSeparation`, `PlateauFirstContact` and
  `PlateauTerminalSliding` by name (my reading of its lines 333 to 427), and the three focused drivers read their
  own directories `PlateauSlideFailure`, `PlateauTopRightCell` and `PlateauLowerRowSeparation`; so the new
  directory is outside every inherited scan.
- `OPEN/targets_fixed.lean` states the targets TA and TB of D2 as propositions under `#check`; it defines nothing. I
  ran it once (`nice -n 19 lake env lean`, 22:52:13 to 22:52:17 GMT, exit 0, no line with error, warning or sorry;
  output `OPEN/targets_fixed_out.txt`): both statements ELABORATE against the baseline sources. Nothing in it is
  proved, and I have not tried to prove any of it in Lean.
- The declarations that the commission names or that the statements use, as my search of this round found them
  (file and line of the declaration's first line; check each before you rely on it; I have read statements, NOT
  proofs, except where said):
  - `TurmiteLean/Highways/PlateauSeparation/Shadow.lean`: `labelDifference` (51), `returnMask` (55),
    `labelDifference_admissible` (59), `field_eq_toggle` (66).
    `TurmiteLean/Parity/DecisionDomains.lean`: `historyParity` (269; by its definition the parity of the actual
    counter at the return time). `TurmiteLean/Parity/ReturnDataBridge.lean`: `BlankReturnDataEq` (57),
    `blankReturnDataEq_iff` (64).
  - `TurmiteLean/Parity/AdmissibleChange.lean`: the structure `AdmissibleChange` (63) with its fields
    `cross_consistent` and `arc_constant`; `changeMask` (78); `AdmissibleChange.constant_on_connected` (146).
    `TurmiteLean/Parity/ComponentToggle.lean`: `toggleOn` (81), `toggleOn_of_not` (87).
  - `TurmiteLean/Parity/History.lean`: `crossesAt` (30), `counters_eq_moves` (34), `W_counters_eq_moves` (52).
    `TurmiteLean/Parity/Walker.lean`: `exitSide` (50). `TurmiteLean/Lattice.lean`: `neighbour` (19), `cross` (22).
  - `TurmiteLean/Parity/IntervalVisits.lean`: `departureCount` (34), `W_symbols_interval` (103).
    `TurmiteLean/Parity/Returns.lean`: `returnTime` (87), `lapIter_succ'` (112), `W_returnTime_symbols` (199),
    `W_returnTime_counters` (207), `atOrigin_W_returnTime` (225). `TurmiteLean/Parity/BoundedReturns.lean`:
    `returnTime_lt_of_lt` (72).
  - `TurmiteLean/Parity/NonRepetition.lean`: `walkFootprint` (58), `cell_mem_walkFootprint` (73),
    `succ_mem_walkFootprint` (114), `extremal_cell_visits` (191). `TurmiteLean/Parity/ExtremalCell.lean`:
    `exists_topRight` (67). `TurmiteLean/Parity/CornerVisits.lean`: `corner_visit_count` (142).
    `TurmiteLean/Parity/ReturnChronology.lean`: `returns_even_cell_raised` (43).
  - `TurmiteLean/Parity/Symbols.lean`: `tiling` (37), `entryPair` (84), `arcEntry` (87), `arcEntry_mem` (103),
    `entryPair_different_arcs` (113), `arcEntry_pair` (119). `TurmiteLean/TruchetTiles.lean`: the two tiles and
    their `mate` (finite case tables as in its lines 27 to 31).
    `TurmiteLean/TilingConnectivity.lean`: `CurveConnected` (17), `curve_equivalence` (18).
  - `TurmiteLean/Highways/PlateauFirstContact/Contact.lean`: `SinglePass` (52), `FirstSinglePass` (57),
    `firstSinglePass_exists` (139), `firstSinglePass_three_le` (168). `.../StoppedShadow.lean`: `zero_below` (97),
    `mask_positive_iff_singlePass` (151). `.../Bounds.lean`: `parity_eq_one_of_ne` (54), `parity_one_ne_zero` (62),
    `historyParity_blank_const_off_gamma` (69), `labelDifference_zero_on_gamma` (93), `gap_bound` (116),
    `gap_bound_parity` (143). `TurmiteLean/Parity/Propagation.lean`: `parity_double` (30).
  - `TurmiteLean/Parity/Lap.lean`: `OnGamma` (27), `onGamma_mate` (49), `visitCount` (70), `lapSymbols` (84),
    `Exchanged` (92), `tiling_lap_of_not` (143), `not_exchanged_of_zero` (176).
    `TurmiteLean/Parity/Companions.lean`: `AttachedAt` (30), `OnCompanion` (34), `GammaCell` (38), `gammaCell_iff`
    (43), `onGamma_lap_confined` (93). `TurmiteLean/Parity/ContactPersistence.lean`: `connected_iff_of_agree` (47).
  - `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` (284 lines; I read its lines 86 to 284):
    `topRight_cell_ne_first_contact` (262); its private `topRight_footprint_witness` (from line 140) obtains the
    cell from `exists_topRight`, its one-or-two departures from `corner_visit_count` and excludes two by the rotor
    conjunct of `BlankReturnDataEq`; its private `singlePass_later_lap` (from line 199) runs the off-Γ argument
    for a chosen half-edge. `TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean` (164 lines, read in
    full by me): `topRight_cell_not_connected_lower_support` (121), `singlePass_support_side` (153).
    `TurmiteLean/Highways/PlateauTerminalSliding/Slide.lean`: `slide_requires_five` (72).

## Design decisions (mine; if your analysis shows one is wrong, say so with evidence — do not deviate silently)
**D1 Destination.** A new directory `REPO/TurmiteLean/Highways/PlateauSouthSupportSide/` with exactly TWO modules,
both in namespace `TurmiteLean.Highways.PlateauSouthSupportSide` (EVERY new declaration, helpers included, lives in
this namespace, so that the later inventory by defining module can recognise it):
- `SouthSide.lean` — contract A;
- `SharedBaseCurve.lean` — contract B; it imports `TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide` and
  `TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` and APPLIES the theorem of A (the commission: "Apply
  A inside B.").
Each module imports the existing modules it needs and nothing more. `TurmiteLean.lean`, every existing module,
`lakefile.toml`, `lake-manifest.json` and `lean-toolchain` stay unchanged; no aggregator module, no third module.

**D2 The fixed statements and the public surface.** `OPEN/targets_fixed.lean` is the specification. Prove its two
`#check`ed propositions as the theorems

    topRight_cell_south_support_side        (TA, in SouthSide.lean)
    topRight_cell_shared_base_curve         (TB, in SharedBaseCurve.lean)

each with the proposition's binders and hypotheses as arguments in the same order and with the bound names of the
file in the conclusion, so that `@topRight_cell_south_support_side` and `@topRight_cell_shared_base_curve` have
exactly the checked propositions as their types. For TA: `(u v : Nat)`, `u % 2 = 1`, `v % 2 = 1`, `u < v`,
`BlankReturnDataEq u v`, `(c : Cell)`, the top-right conjunction for `c` (bound name `d`); conclusion
`labelDifference u v ⟨c, Side.south⟩ = 1`. For TB: `(u v ρ : Nat)`, `u % 2 = 1`, `v % 2 = 1`, `u < v`,
`BlankReturnDataEq u v`, `FirstSinglePass u v ρ`, `v = u + ρ + 2`, `(c : Cell)`, the same top-right conjunction;
conclusion `∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ labelDifference u v ⟨y, b⟩ = 1 ∧
(tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩`. Write `Parity.blank` where the file does,
and the two times as `returnTime Parity.blank blank_blockAligned.finiteRotorSupport u` and `... v`, in full, in the
statements.

These two are the ONLY public declarations, one per module. Every helper is a `private theorem`. The modules
contain NO `def`, `abbrev`, `instance`, `structure`, `notation`, `macro`, `syntax`, `attribute` or `set_option`
command (each would add declarations to the inventory or is rejected by the later scan). If a proof seems to need
more heartbeats, split it into helpers instead. If B needs a fact that A's module proves privately, prove it again
privately in B's module or tell me which helper you would rather make public, why, and what you propose; do not
decide that alone.

Notes on the specification (mine; check each, and tell me if one is wrong):
- **TA is contract A.** The commission: "The public contract uses only the common return hypotheses and TopRight.
  Derive the single departure, mask membership and arc facts used by your proof. Keep ρ, the gap equality and the
  outcome of the +2 slide out of A's hypotheses." TA has no ρ at all. The cell is PRESCRIBED: `c` is bound before
  its top-right hypothesis, and the theorem is about that cell, not about some cell.
- **TB is contract B**, for "the same prescribed c★". It keeps `u < v` as a hypothesis although the gap equality
  implies it (the commission's "Throughout" lists it). The commission: "Both contracts must work without a failed
  slide or a lower bound on ρ." Add neither `4 ≤ ρ`, nor a hypothesis on `BlankReturnDataEq (u + 2) (v + 2)` in
  either direction, nor a parity hypothesis on ρ.
- **Route for A (the commission's section 2): follow it step by step; where you depart from it, say where and
  why.** In my reading it has these steps, and the hand-back asks where each is carried out:
  (a1) *The single departure of the prescribed cell in the actual half-open interval [t(u), t(v)).* The commission:
  "One way to obtain the departure count for the prescribed cell is firstSinglePass_exists followed by
  topRight_cell_ne_first_contact. Identify its witness with c★ by the row maxima in both directions, then the column
  maxima on their common row. The public existential in returns_even_cell_raised alone does not identify c★." That
  is ONE way, the commission's. I see a second, which you may weigh against it: `corner_visit_count` is public and
  takes any footprint cell whose north and east neighbours lie outside the footprint; the row maximum excludes the
  north neighbour and the column maximum the east neighbour of the prescribed cell (step (a3) needs both facts
  anyway), which gives one or two departures directly, and two is excluded through the rotor conjunct of
  `BlankReturnDataEq` as the private `topRight_footprint_witness` does. Choose; say which you took and why; either
  way the departure count must be established for the PRESCRIBED cell.
  (a2) *Mask membership.* "W_symbols_interval and W_returnTime_symbols turn the single departure into a symbol
  increment of one at c★. The symbol therefore changes. By field_eq_toggle and toggleOn_of_not, c★ lies in
  returnMask u v."
  (a3) *The two outside neighbours and the moves.* "The row maximum excludes c★’s north neighbour from F. The
  column maximum excludes its east neighbour. For every move in the interval, place both endpoints in F using
  cell_mem_walkFootprint and succ_mem_walkFootprint. The final move lands at the common return cell." THE CLOSING
  MOVE is the move at the last time t(v) − 1, whose end cell is the head cell at the time t(v), outside the
  half-open list of times; `succ_mem_walkFootprint` takes the equality of the head cells at the two return times as
  a hypothesis. The commission's hand-back list names "the proofs of the closing-move and component-agreement
  steps": write this step so that it can be pointed at (a helper of its own with a docstring).
  (a4) *Counters.* "Use crossesAt and W_counters_eq_moves (TurmiteLean/Parity/History.lean) to show the north and
  east counters are unchanged between the two returns. Convert those counter equalities to δ = 0 on the two named
  sides." (`historyParity` is the counter's parity at the return time; equal counters give equal labels, and a
  parity added to itself is 0.)
  (a5) *Pairing and the value at the literal south side.* "Mask membership distinguishes the two entry-arc labels.
  By labelDifference_admissible and arc constancy, the two zero sides must be paired together in Tᵤ. The south–west
  arc carries one. Prove the claimed value at the literal Side.south." The commission adds: "An equivalent checked
  argument is welcome." The value is to be proved at `Side.south` itself, not at "a side of the support arc".
- **Route for B (the commission's section 3): follow it step by step; where you depart, say where and why.** With
  r = u + ρ and q★ = ⟨c, Side.south⟩ kept fixed throughout:
  (b1) "By A and historyParity_blank_const_off_gamma, some lap j in [u,v) has q★ on Γⱼ. By
  labelDifference_zero_on_gamma none through r does. Thus r < j < v, and equality gives j = r + 1."
  (b2) "Apply onGamma_lap_confined to q★ on the next origin curve. Since q★ is off Γᵣ, OnCompanion and AttachedAt
  give a singly passed, exchanged site y and a side b off Γᵣ connected to q★ in Tᵣ."
  (b3) THE COMPONENT-AGREEMENT STEP. "Justify tile agreement on every cell incident to C★ through Tᵣ. If such a
  cell z were visited at u + k with k < ρ, gammaCell_iff and labelDifference_zero_on_gamma would supply a side with
  δ = 0. Its side on C★ has δ = 1 by AdmissibleChange.constant_on_connected in Tᵤ. Show these values put z in the
  mask using the two base arcs and their entry sides. This contradicts zero_below. Zero visits keep each tile fixed
  by not_exchanged_of_zero and tiling_lap_of_not. Induct up to r. Apply connected_iff_of_agree with T = Tᵤ and
  T′ = Tᵣ to transfer the attachment connection back to Tᵤ. The agreement needed ends before the exchanges of lap r
  take effect." Write this step, too, so that it can be pointed at: a helper for "two sides of a cell with
  different δ put the cell in the mask", a helper for the tile agreement up to r on the cells of C★, and the
  transfer.
  (b4) "At this same y, the side b now has δ = 1, while a side traversed on Γᵣ has δ = 0. Deduce mask membership.
  Together with the attachment’s visit count of one this gives SinglePass u v ρ y."
  (b5) "Apply topRight_cell_not_connected_lower_support at s = Side.south to rule out y.2 ≤ −1 and conclude
  0 ≤ y.2."
- **What must NOT be proved, stated or suggested.** Neither module asserts that a pair (u, v) with the hypotheses
  exists, nor that none exists. Neither states anything about a prescribed upper contact, the general same-side
  case v > u + ρ + 2, base anchors, terminal pairs or reachability (the commission: "Existence of an actual equality
  pair, sharing for a prescribed upper contact, and the general same-side case remain open. Leave anchor and
  reachability audits for later."). The scope statements of the commission's section 3, last bullet (even ρ by
  `gap_bound_parity`; ρ = 4 and `slide_requires_five`) belong to the report of a later phase and to the docstring
  as remarks; they are not hypotheses and need no new theorem.

**D3 Documentation in the modules.** Each module opens with a docstring that says: new in the M2 milestone of
2026-12-06; what it formalises (for A: the premise P★ of step 0 of section 5 of
`docs/m2_lower_row_separation_equality_case_report.md`, left there as a paper premise; for B: the shared-curve
corollary of that section, steps 1 to 12); that it changes no existing module, definition or theorem statement;
what it proves, with the exact times, the half-open footprint, the tiling and the label difference written out;
which hypotheses the theorem has and which it does not have; how the proof goes, step by step, naming the helper of
each step; what it inherits (name the declarations); that the theorem is CONDITIONAL on its hypotheses and that the
module does not assert that such a pair of returns exists; what stays open or outside (the last note of D2). Each
public theorem has a docstring in plain words. Each private helper has a one-line docstring. End each module with
`#print axioms` for its public theorem. The later source scan rejects, ANYWHERE in a module (docstrings and
comments included): the words `sorry`, `admit`, `axiom` (singular), `native_decide`, `unsafe`, `implemented_by` as
whole words, and the substrings `#eval`, `#reduce`, `#compile`, `run_cmd`, `run_elab`, `run_meta`,
`builtin_initialize` and `set_option` (my reading of lines 108 and 109 of
`scripts/plateau_lower_row_separation/check_outputs.py`; check it). In the code (comments and strings removed) it
also rejects `@[` (its line 193) and, ANYWHERE as a whole word, every declaration and command word that its header
lists at lines 15 to 18 (`instance`, `attribute`, `notation`, `macro`, `syntax`, `elab`, `opaque`, `partial`,
`initialize`, `export`, `def`, `abbrev`, `structure`, `inductive`, `class`, `deriving`, `infix`, `prefix`, `postfix`
and their variants — so none of these words may be used even as a local name); and it expects each `theorem` at the
start of a line, after at most `private`, followed by a name without a dot (its lines 19 to 22: a private helper
is named `[A-Za-z][A-Za-z0-9_']*`, a public theorem by its target short name). Check that reading too.

## Phase 1 — the modules (the only repository change: two new files in one new directory)
0. Preflight, read-only: `date -u`; HEAD; `branch --show-current`; the status per rule 4 (expected 18 lines; among
   them the one line of the record); nothing staged (`diff --cached --name-only`, 0 lines); create `A` and
   `A/private`; `nice -n 19 lake env lean --version`. Log the clock.
1. Read the commission and `OPEN/*` in full; read `REPO/AGENTS.md` in full; read the record, section 5 of the proof
   guide, line 37 of the reachability audit with its surroundings and section 1 of the corrections note (rule 8);
   read the modules that hold the declarations listed above, and whatever else you need (named files only; rule 7).
   Read the actual theorem statements; do not rely on the summaries in the reports or in this brief where a
   repository declaration exists.
2. MODULE A. Create
   `/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean` and prove TA.
   Compile one process at a time. When it is final:
   `nice -n 19 lake build TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide` with its output kept in
   `A/build_SouthSide.txt`; then the final module explicitly,
   `nice -n 19 lake env lean /Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean`,
   output in `A/lean_SouthSide.txt`. Record its sha256 in your log before you begin B.
3. MODULE B. Create
   `/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean` and
   prove TB, applying TA. When it is final:
   `nice -n 19 lake build TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve`, output in
   `A/build_SharedBaseCurve.txt`; then `nice -n 19 lake env lean` on the final file, output in
   `A/lean_SharedBaseCurve.txt`. If you had to change module A while working on B, rebuild A as in step 2 under new
   output names and say so.
4. The repository build `nice -n 19 lake build`, output in `A/build_repository.txt` (start it in the BACKGROUND,
   rule 9; if Lake rebuilds inherited modules, let it finish and say so). Record every warning verbatim; the final
   modules compile without warnings.
5. Conformance, by your own run and SEPARATELY WRITTEN (the commission: "Check them with separately written Lean
   examples. Include an example that obtains the existing c★ from topRight_cell_ne_first_contact and applies both
   results to that very witness. This binds the label and the shared curve to the one-departure cell known to differ
   from every first-contact cell."; I have written a second set of my own, which you will not see before yours is
   frozen): `A/conform.lean` imports your two modules AND
   `TurmiteLean.Highways.PlateauTopRightCell.FirstContact` and, in a namespace of its own, writes the contracts FROM
   THE COMMISSION'S NOTATION — a local `abbrev TopRight (F : List Cell) (c : Cell) : Prop` that is the displayed
   predicate, local abbreviations for t, F, Tᵢ and δ as the commission's section 1 defines them — and contains these
   `example`s, each closed by the published theorems applied to hypotheses, with anonymous-constructor plumbing and
   index arithmetic only: (i) contract A for a prescribed cell; (ii) contract B for the same prescribed cell;
   (iii) THE BINDING EXAMPLE: for odd `u < v`, `BlankReturnDataEq u v`, `FirstSinglePass u v ρ` and
   `v = u + ρ + 2`, obtain the cell from `topRight_cell_ne_first_contact` ONCE and prove, for that very cell: its
   top-right conjunction, its one departure, that it differs from every first-contact cell, the label 1 at its
   south side (by TA), and the sharing contact of TB on the curve of its south side; (iv) contract B with
   `FirstSinglePass u v 4` (no lower bound on ρ is assumed; the gap equality then reads v = u + 6); (v) A and B
   each with `BlankReturnDataEq (u + 2) (v + 2)` as an additional, unused hypothesis (no FAILED slide is assumed);
   (vi) the two propositions of `OPEN/targets_fixed.lean`, generated from that file by script and not retyped, as
   `example : <proposition> := @topRight_cell_south_support_side` and
   `example : <proposition> := @topRight_cell_shared_base_curve`. Then, for each of the two theorems, `#check
   @<name>` twice, once plainly and once under `set_option pp.proofs true in` (the plain form prints the proof
   argument of `returnTime` as `⋯`), and `#print axioms <name>`. (The star of c★ is not an identifier character:
   write `c`.) Run `nice -n 19 lake env lean /private/tmp/claude-501/s/287161708042/scratchpad/ssc/conform.lean`
   with the output in `A/conform_out.txt`. Allowed dependencies: `propext`, `Classical.choice`, `Quot.sound` only.
6. Inventory by defining module, by your own run: `A/inventory.lean` imports the two modules and lists, sorted,
   every constant of the environment whose DEFINING MODULE is one of the two new modules (private and generated
   auxiliary constants included), each with its kind (theorem, definition, ...), its module and whether it is
   private — the technique of `scripts/plateau_lower_row_separation/KernelAudit.lean`. Output
   `A/inventory_out.txt`. Report the total, the count per module, the public names (exactly two expected, one per
   module), the kinds, and EVERY constant whose name does not lie in the namespace or is generated: the later audit
   must know them.
7. Scans by script, output `A/scan.txt`: the modules contain none of the tokens of D3's last two sentences; list
   every `decide`, `rfl`, `simp`, `omega` call whose goal mentions a numeral index or time of `lapIter`,
   `visitCount`, `returnTime`, `walkFootprint`, `tiling`, `historyParity` or a counter — there should be none (the
   numerals of the statements are the offset 2 added to variable indices, the cell coordinate 0 and the parities 0
   and 1, which are not concrete indices or times) — each with its line and what it proves.
8. State check, read-only: the status per rule 4 (expected 19 lines: the 18 of step 0 and the new directory);
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks diff --stat` (empty: no tracked file changed);
   nothing staged; `shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_ssc/tracked.sha256`
   with its output in a file under `A` and the count of lines ending `: OK` (expected 9,982) and of other lines
   (expected 0) in your log.

## Later phases (do NOT start them; each needs my go-ahead)
A focused driver for the new declarations under a new folder of `scripts/` (signatures and the contract examples;
an inventory by defining module with exact kernel identities and dependencies; the source scan), modelled on
`scripts/plateau_lower_row_separation/`; the focused exporter and nanoda check from an isolated final-source
snapshot with controls and one rejected proof-body mutation per public target (run by the session; you run no build
while it runs); ONE run each of the four inherited drivers and of the new one, serially, each into a genuinely
fresh destination, with the inherited outputs compared byte for byte against their baseline blobs; then the proof
report and the evidence, each text read adversarially by the other party before anything is placed; ONE local
commit of explicit paths. Keep your logs so that each file's maker can be named.

## Hand-back 1 (through your final message; concise; findings as TEXT here, in no file)
First line `PHASE 1 COMPLETE: both modules compiled; nothing staged` or `STOPPED: ...`. Then, each on its own: each
module (lines, bytes, sha256, its import list); what compiled, with times and every warning; the repository build's
last line; conformance (the examples of step 5, all accepted or which not; the `#check` outputs verbatim); the
dependencies printed by `#print axioms` for each theorem; the inventory (total, per module, the two public names,
every private helper with its statement in one line, every generated constant, every constant outside the
namespace); for TA, WHERE (module lines, helper names) each of the steps (a1) to (a5) is carried out, WHICH way you
took for (a1) and why, where the two neighbours are excluded, where THE CLOSING MOVE is handled and how, where the
counter equalities become δ = 0, and where the value at the literal `Side.south` is concluded; for TB, WHERE each of
the steps (b1) to (b5) is carried out, where A is applied, where THE COMPONENT AGREEMENT is proved (the mask helper,
the induction up to r, the transfer by `connected_iff_of_agree`) and which hypotheses each helper has; where a proof
departs from the commission's route, and why; every use listed by the scan of step 7; anything of a target not
achieved exactly as fixed, with the first missing implication as a Lean proposition and the strongest checked
result; any design objection (D1 and D2 above all: say whether you read the inherited driver as I do); any note of
this brief that is wrong; anything in the commission that this brief gets wrong; every failure, rerun, breach and
harness display with its clock reading — count your messages with more than one tool call, your commands with a
relative repository path and your commands with a second `cd` before you write "none"; whether your context was
compacted, with the clock reading you logged; what you did NOT do.
