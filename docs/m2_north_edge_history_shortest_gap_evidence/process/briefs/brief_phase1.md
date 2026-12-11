# Brief — M2: the north-edge history criterion at the shortest strict gap (branch `lean/m2-north-edge-history-shortest-gap-2026-12-10`): Phase 1 (the two Lean modules)

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_neh.txt` (56 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of an
existing Lean source, definition or theorem statement, a change of a verifier or of one of its drivers, a change of
the default branch, or any network use.

The commission asks for two public Lean theorems (its section 1: F1, at every pair of odd returns with equal return
data; F2, at the shortest strict gap v = u + ρ + 3), a report that also carries forward two corrections to the paper
audit of the previous milestone (its section 2), their verification, and one additions-only local commit (its
section 3). THIS PHASE IS THE TWO LEAN MODULES ONLY: the module of F1 first, then the module of F2, which applies
F1. Do not draft the report now, and write no driver.

The commission's first paragraph reports an independent review ("The independent review accepts the main deductions of the paper audit at 0145710df90a1a7da935e727d1d2a663ade05bcd, sole parent de9e66fe2d18c6b47dfeeffcb2a1b62f6803e509.").
You do not have that review's text: you have this sentence and the commission's section 2, which states the two
corrections in the author's words. The commission also says: "F2 gives a criterion at hypothetical shortest-gap pairs. Forcing odd north-edge history at every such pair (P3), proving Visit at all strict gaps (P), and establishing whether such a pair exists remain separate questions." Nothing
in this milestone claims otherwise: both theorems are conditional, and neither asserts that a pair of returns with
these hypotheses exists.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (the only writable project tree; the branch is created; HEAD is
  `0145710df90a1a7da935e727d1d2a663ade05bcd`, the commission's baseline; its one parent is
  `de9e66fe2d18c6b47dfeeffcb2a1b62f6803e509`; `lean-toolchain` is `leanprover/lean4:v4.34.1`).
- `SP` = `/private/tmp/claude-501/s/287161708042/scratchpad`
- `A` = `SP/neh` (YOUR scratch; it does not exist yet: create it, and `A/private` in it). `OPEN` =
  `SP/neh_inputs_open` (read-only: this brief; `commission_neh.txt`, the author's 56 lines extracted by script from
  the session record, sha256 `f7b1a90893886895ad308345f8599a7ab0f8d1f607b26a6e252783459ce31319`; `targets_fixed.lean`
  (70 lines) with its output `targets_fixed_out.txt` (38 lines); `lean_files_no_replay.txt`,
  the 339 tracked Lean files of the library outside the six closed modules: the root `TurmiteLean.lean` and 338
  files under `TurmiteLean/`).
- `B` = `SP/baseline_neh` (read-only hash lists taken before any work). In this phase you use ONE of its files:
  `tracked.sha256` (11,732 files). You do not open its other files.
- Every other folder under `SP` is mine or belongs to an earlier milestone: do not list, read or write there
  (`SP/review_neh`, `SP/svf`, `SP/review_svf`, `SP/agv`, `SP/review_agv` and the others). Your texts are to be
  written from the sources, not from my notes.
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
   yours computes a lap, a stage, a walk, a footprint, a tiling, a curve, a visit count, a counter, a history label
   or any other object of the turmite.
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
   or `m2_north_edge` (a `/usr/bin/grep -E` over that file).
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
   `m2_north_edge_history_shortest_gap_instruction_verbatim.md` (the commission's record, 67 lines);
   `m2_strict_gap_visit_forcing_audit.md` (140 lines; the paper audit whose lines 125 to 128 state F1 and F2 and
   whose sections 2 and 3 hold the paper derivations that the two theorems formalise). Under `scripts`:
   `plateau_all_gap_sharing/KernelAudit.lean` (82 lines; the inventory technique, step 6) and
   `plateau_all_gap_sharing/check_outputs.py` (527 lines; its header and its token lists, which a later source scan
   of your modules will apply). Nothing inside any `REPO/docs/*_evidence` folder or any other folder under
   `REPO/docs` is opened, listed or searched, no other file under `REPO/docs` is opened, and no search list is built
   from a git filter that can reach `docs/`. All these files are FROZEN: read, never changed. The audit is read as
   the paper source of F1 and F2 only: the two corrections to it (the commission's section 2) are the business of a
   later phase, and nothing of its obstruction list or of its section 5 goes into a module. Nothing under
   `/Users/liamwelsh/.codex/` or `~/.claude` is read, listed, written or executed by you; nothing under the
   harness's `tasks/` or `tool-results/` folders is opened.
9. Lean and Lake: run them only with the repository as working directory; check `lake env lean --version` once and
   log it (expected: version 4.34.1). No toolchain or dependency change, no `lake update`, no `lake clean`, no
   `elan` command. ONE build or checker process at a time, ALWAYS as `nice -n 19 ...`; never start a second while
   one runs. A run that may take longer than about two minutes is started with the Bash tool's BACKGROUND option,
   its output redirected by the command itself into a file under `A`, with a line holding the exit status and
   `date -u` written by the same command line when it ends; between such a launch and the harness's completion
   notice: NO Bash command at all (text work with Write, Edit and Read on your own files is allowed). In this phase
   you run ONLY: `lake env lean --version`,
   `lake build TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory`,
   `lake build TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion`, `lake env lean <one file>` and, once
   at the end, the repository build `lake build`. You do NOT run `scripts/verify_parity.sh`, another verifier
   script, an exporter or nanoda.
10. The commission's exclusions, to the letter. No `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`,
    `implemented_by` (the commission: "Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts.").
    "No stage evaluation anywhere, including scratch, #eval or #reduce. No empirical run, trajectory replay, simulation, Golly, M5 work or Addendum 4." So: no `#eval`, no `#reduce`, scratch probes
    included; all reasoning symbolic, at the VARIABLE return indices u, v, ρ. No module, probe or scratch
    calculation constructs or evaluates a concrete stage — no `decide`, `rfl`, `simp`, `omega` or `norm_num` whose
    goal evaluates a lap, a field `lapIter n ...`, a visit count, a history label, a counter, a return time, a walk,
    a footprint, a tiling or a curve at a concrete numeral index or time. Allowed: symbolic induction; arithmetic on
    indices, offsets, times, visit counts, counters and cell coordinates; finite case tables over symbols, parities,
    rotors, tiles and sides (as the existing `cases t <;> cases s <;> decide` lemmas do); offsets added to the
    variable indices; definitional unfolding of a definition at a variable index; the column identity
    `return_column_symbol_flux_emod_four` instantiated at the LENGTH `L = 1` (a length of a column segment, not a
    stage index or a time) and the unfolding of `alternatingSum` at that length.
11. Never delete, move or overwrite a file in the repository. You change NO existing file in this phase: not a Lean
    source, not `TurmiteLean.lean`, not `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`, not a script, not
    a report, not the audit, not the record. The TWO repository files you create are each created ONCE, new (mode
    644). Nothing is staged. In `A` do not delete either: a result gets a new name. While you are still developing
    a new Lean module you may edit it in place with the Edit tool (it is your own new, uncommitted file).
12. If the harness refuses or blocks a command of yours: STOP at once. Do not retry it in another form, through
    another tool, by a script, or by changing a permission or mode; do not ask me to run it for you. Keep what you
    had prepared, copy the refusal text exactly into `A/conduct.txt` and hand back with the first line
    `STOPPED: harness refusal`. An ordinary error of a command (a typo, a failing proof, a file-system permission
    error) is not a refusal: log it in `A/failures.txt` and continue.
13. Logs in `A`: `clock.txt` (a `date -u` reading at every step, taken by a command, never typed from memory),
    `failures.txt` (every failed or rerun command, at once, with the reason — failed compilations of a proof under
    development are counted, with the number of attempts, not listed one by one; a RERUN of a check counts as an
    entry of its own, each time), `conduct.txt` (breaches; harness displays), `steps_log.txt`. NO scratch file or
    directory name may contain the letters `report` or `finding` (in earlier milestones the harness refused such
    Writes from a subagent): use `rep`, `text` or `doc`. Findings, objections and decisions of yours are TEXT in
    your hand-back, never a file of their own. Keep what a command DISPLAYS bounded: long outputs go into files
    under `A`.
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
    the module, compiling); do not weaken a statement yourself, and do not add a hypothesis yourself. If F1 is
    proved and F2 is not, that is a hand-back of this kind, not a failure to hide.

## What the orchestrating session established before you (read-only; nothing proved)
- Starting point, by my state check of 22:31:23 GMT on 2026-12-10: HEAD and toolchain as above; nothing
  staged; no tracked file changed; 18 status entries, all untracked: the author's 17 and the record
  `docs/m2_north_edge_history_shortest_gap_instruction_verbatim.md` (67 lines; its last 56 are the commission),
  which I placed at 22:24:58 GMT and which is the only change in the tree so far; 11,732 tracked paths. The branch
  was created at 22:23:10 GMT (the reflog's time). The baseline commit was pushed to the remote at 22:18:42 GMT on
  the author's typed word, before this milestone began; nothing of this milestone is pushed.
- The compiled library of the baseline is present under `.lake/build` (ignored by git): my targets file, which
  imports `TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing`, elaborated against it.
- WHERE THE MODULES GO, and why (my reading; tell me if you read the scripts differently). The commission has seven
  inherited drivers run on the final tree and their outputs compared byte for byte with baseline blobs, and the
  commit is additions-only. By my search of the seven driver scripts for `Highways` (22:26:20 GMT):
  `scripts/verify_parity.sh` reads `TurmiteLean/Highways` with the non-recursive pattern `*.lean` (its line 394)
  and names the four directories `Plateau`, `PlateauSeparation`, `PlateauFirstContact` and `PlateauTerminalSliding`
  (its 42 lines holding `Highways` name no other directory of `TurmiteLean/Highways`); each of the six focused
  drivers names exactly one directory, its own (`PlateauSlideFailure`, `PlateauTopRightCell`,
  `PlateauLowerRowSeparation`, `PlateauSouthSupportSide`, `PlateauFirstContactVisitCount`, `PlateauAllGapSharing`),
  and the sixth compiles and inventories EVERY `.lean` file of `TurmiteLean/Highways/PlateauAllGapSharing` (its
  lines 494 and 512). The root `TurmiteLean.lean` holds no line with `Highways`. So a new file inside an existing
  directory of a focused driver would change that driver's outputs; the new modules go into a NEW directory beside
  the ten existing ones, `TurmiteLean/Highways/PlateauNorthEdgeHistory/`, which is outside every inherited scan.
  This is how I read the commission's "Give them descriptive public names in a fresh sibling module or modules." Do NOT put a file
  into an existing directory.
- `OPEN/targets_fixed.lean` states the two targets of D2 as propositions under `#check`; it defines nothing. I ran
  it (`nice -n 10 lake env lean`, 22:22:25 to 22:22:29 GMT, exit 0, empty standard error; output
  `OPEN/targets_fixed_out.txt`): both statements ELABORATE against the baseline sources. Nothing in it is proved,
  and I have not tried to prove any of it in Lean. I compared both with the audit's lines 126 and 127: they are
  the audit's (F1) and (F2) with the hypotheses written as arguments.
- The declarations that the commission names or that the statements use, as my search of this round found them
  (file and line of the declaration's first line, displayed between 22:20 and 22:31 GMT; check each before you rely
  on it; I have read the STATEMENTS named here, and the proofs only where said):
  - `TurmiteLean/Parity/Symbols.lean` (124 lines): `Parity` (28; it is `Fin 2`), `parity` (31), `increment` (43).
    `TurmiteLean/Parity/Transport.lean` (186 lines): `natParity` (78), `natParity_succ` (80), `originIter_eq` (87;
    `originIter k o = o + natParity k`). `TurmiteLean/Parity/Propagation.lean` (179 lines): `parity_add_zero` (28),
    `parity_double` (30), `Certificate.gamma_label` (37; on the origin curve the certificate's label is the origin
    label).
  - `TurmiteLean/Parity/DecisionDomains.lean` (340 lines): `originIter_odd` (259), `historyParity` (269). Its
    definition, lines 269 to 271: `historyParity σ₀ hb i p` is the parity of
    `(W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters p`, written as a `Fin 2` literal with the value
    `... % 2`. `TurmiteLean/Parity/History.lean` (187 lines): `stageCertificate_eq_history` (109).
  - `TurmiteLean/Parity/IntervalVisits.lean` (133 lines): `departureCount` (34), `W_symbols_interval` (103; the
    symbol at time `a + n` is the symbol at time `a` plus `increment` of the number of departures at the times
    `a, …, a + n − 1`). `TurmiteLean/Parity/Returns.lean` (270 lines): `W_returnTime_symbols` (199),
    `W_returnTime_counters` (207). `TurmiteLean/Parity/NonRepetition.lean` (278 lines): `walkFootprint` (58),
    `parity_zero_of_rotor_add_one` (142; `rotorOf (s + increment 1) = rotorOf s → parity s = 0`), `increment_one`
    (146). `TurmiteLean/Parity/ReturnDataBridge.lean` (175 lines): `BlankReturnDataEq` (57),
    `blankReturnDataEq_iff` (64).
  - `TurmiteLean/Parity/VisitFluxHistory.lean` (95 lines): `return_column_symbol_flux_emod_four` (45; for all
    `k L : Nat` and `j y₀ : Int`: the alternating sum over `a < L` of the values of the actual symbols at
    `(j, y₀ + a)` at the return time of `k`, modulo 4, equals the counter at `⟨(j, y₀), Side.south⟩` minus
    `(-1) ^ L` times the counter at `⟨(j, y₀ + L), Side.south⟩`, modulo 4, all as integers).
    `TurmiteLean/Parity/VisitFlux.lean` (214 lines): `alternatingSum` (36).
  - `TurmiteLean/Highways/PlateauFirstContact/Contact.lean` (195 lines): `SinglePass` (52), `FirstSinglePass` (57),
    `firstSinglePass_exists` (139; `∃ τ, FirstSinglePass i j τ ∧ i + τ < j`). `.../Bounds.lean` (254 lines):
    `parity_one_ne_zero` (62), `historyParity_blank_const_off_gamma` (69; if `p` lies on none of the origin curves
    of the stage fields at `i + m` with `m < n`, the label of `p` at `i + n` equals the label at `i`),
    `labelDifference_zero_on_gamma` (93; for every `k ≤ τ` and every half-edge on the origin curve of
    `lapIter (i + k) Parity.blank`; I read its proof's first lines, which obtain
    `historyParity Parity.blank blank_blockAligned (i + k) q = originIter (i + k) 0` on that curve).
  - `TurmiteLean/Highways/PlateauSeparation/Shadow.lean` (218 lines): `labelDifference` (51; the sum of the history
    labels at the two returns).
  - `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` (284 lines): `topRight_cell_ne_first_contact`
    (262; it gives a cell with the top-right conjunction, `departureCount ... = 1` at the times t u, …, t v − 1,
    and the difference from every single-pass cell).
  - `TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean` (377 lines; I read its lines 84 to 122 and 344 to
    362): the PRIVATE helpers `topRight_cell_unique` (89) and `topRight_cell_one_departure` (101; its proof, lines
    115 to 118, is the commission's route to the single departure); the public
    `topRight_cell_south_support_side` (348; arguments `u v hu hv huv h c hc`, no ρ; conclusion
    `labelDifference u v ⟨c, Side.south⟩ = 1`).
  - `TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean` (206 lines): `topRight_cell_shares_iff_visit`
    (180; its conjunction on `c` at lines 182 to 190).
  - `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean` (505 lines; I read its lines 257 to 345):
    the three public theorems `topRight_cell_shares_iff_onGamma_succ` (425),
    `topRight_cell_not_shares_iff_onGamma_succ_succ` (455) and `topRight_cell_onGamma_succ_xor_succ_succ` (481),
    each with the arguments `u v ρ hu hv huv h hρ (hgap : v = u + ρ + 3) c hc`; and the PRIVATE helpers
    `history_label_succ` (259), `onGamma_succ_or_succ_succ` (272) and `onGamma_succ_xor_succ_succ` (303), whose
    proofs show how the label of a half-edge is carried across laps that do not carry it.

## Design decisions (mine; if your analysis shows one is wrong, say so with evidence — do not deviate silently)
**D1 Destination.** A new directory `REPO/TurmiteLean/Highways/PlateauNorthEdgeHistory/` with exactly TWO modules,
both in namespace `TurmiteLean.Highways.PlateauNorthEdgeHistory` (EVERY new declaration, helpers included, lives in
this namespace, so that the later inventory by defining module can recognise it):
- `ColumnHistory.lean` — the commission's F1: the theorem TF1 and its private helpers;
- `GapThreeCriterion.lean` — the commission's F2: the theorem TF2 and its private helpers; it imports
  `TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory` and APPLIES the public theorem TF1 (the commission:
  "This gives the earlier label at qS in each case; use F1 to transfer it to qN and finish both directions."). So ONE import,
  `import TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion`, gives both public names.
Each module imports the existing modules it needs and nothing more. The private helpers of `SouthSide.lean` and of
`ShortestGap.lean` cannot be reached from another module, so the ones you need are proved again privately (the
commission: "Base the proof on accepted declarations and derive any required private helpers in the new module."). `TurmiteLean.lean`, every existing module, `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain` stay unchanged; no aggregator module, no third module.

**D2 The fixed statements and the public surface.** `OPEN/targets_fixed.lean` is the specification. Prove its two
`#check`ed propositions as the theorems

    topRight_cell_even_and_south_history_eq_north_history       (TF1, in ColumnHistory.lean)
    topRight_cell_visit_iff_north_history_odd_of_gap_three      (TF2, in GapThreeCriterion.lean)

each with the proposition's binders and hypotheses as arguments in the same order and with the bound names of the
file in the conclusion, so that `@<name>` has exactly the checked proposition as its type. The arguments of TF1, in
this order: `(u v : Nat)`, `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v`, then `(c : Cell)` with its
top-right conjunction (bound name `d`). The arguments of TF2: `(u v ρ : Nat)`, `u % 2 = 1`, `v % 2 = 1`, `u < v`,
`BlankReturnDataEq u v`, `FirstSinglePass u v ρ`, `v = u + ρ + 3`, then `(c : Cell)` with its conjunction — the
order of the three public theorems of `ShortestGap.lean`. Write `Parity.blank` where the file does, the two times as
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport u` and `... v`, in full, and the two history labels
as `historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩` and
`historyParity Parity.blank blank_blockAligned u ⟨(c.1, c.2 + 1), Side.south⟩`. TF1's conclusion is the conjunction
in the commission's order (evenness, then the equality with the south side of `c` on the left). TF2's conclusion is
the equivalence with the existential statement on the left (bound names `z`, `s`; the connection, then the positive
visit count of the lap `u + ρ` at `z`) and the equation `... = 1` on the right.

These two are the ONLY public declarations. Every helper is a `private theorem`. The modules contain NO `def`,
`abbrev`, `instance`, `structure`, `notation`, `macro`, `syntax`, `attribute` or `set_option` command (each would
add declarations to the inventory or is rejected by the later scan). In particular the commission's Visit(c), qS,
qN, t and F get NO definition of their own: the public statements carry them written out. If a proof seems to need
more heartbeats, split it into helpers instead.

Notes on the specification (mine; check each, and tell me if one is wrong):
- **The cell is PRESCRIBED and both half-edges are literal.** `c` is bound before its conjunction, the conjunction
  of `VisitCriterion.lean` lines 182 to 190 character for character; qS is the literal `⟨c, Side.south⟩` and qN the
  literal `⟨(c.1, c.2 + 1), Side.south⟩` at every occurrence in both statements (the commission:
  "Write qS = ⟨c, Side.south⟩ and qN = ⟨(c.1, c.2 + 1), Side.south⟩. The latter represents the north edge of c from the neighbouring cell."); `z`, `s` are existential. Both labels are read at the return `u` (the
  commission: "Both history labels below are read at t(u).").
- **No extra hypothesis.** The commission: "F1 has no ρ parameter, first-contact hypothesis, gap restriction or unvisited-neighbour premise." So TF1 has no
  ρ, no `FirstSinglePass`, no gap equality or inequality (the only order hypothesis is `u < v`), and no hypothesis
  on the visited set near `c`; the offset that the route needs is obtained INSIDE the proof from
  `firstSinglePass_exists`. For TF2: "Use the literal cell, sides, time and base tiling above in the elaborated contract."
  "Accept no extra hypothesis selecting a contact, a sweep lap, a label, a slide outcome or terminality." So TF2 has, beyond TF1's hypotheses, exactly
  `FirstSinglePass u v ρ` and `v = u + ρ + 3`: no lower bound or parity hypothesis on ρ, no hypothesis on
  `BlankReturnDataEq (u + 2) (v + 2)` in either direction, no terminal hypothesis, no preselected contact or lap.
- **The left-hand side of TF2 is bare.** The commission: "The visit is to z. The incidence of ⟨z,s⟩ on the base curve imposes no requirement that the lap traverses s." The count is
  `visitCount (lapIter (u + ρ) Parity.blank) z` at the CELL `z`; the side `s` occurs only in the connection, which
  holds in the tiling of the stage field at `u`. It is the right-hand side of `topRight_cell_shares_iff_visit`,
  character for character.
- **Route for F1: follow the commission step by step; where you depart from it, say where and why.**
  "One proof route obtains a single departure at the prescribed c. Use firstSinglePass_exists internally, then topRight_cell_ne_first_contact and uniqueness from the two coordinate maxima." "The private helpers in PlateauSouthSupportSide/SouthSide.lean lines 89–118 give the argument." So the
  single departure, `departureCount Parity.blank (t u) (t v − t u) c = 1`, is proved again privately (models:
  `topRight_cell_unique` and `topRight_cell_one_departure` of `SouthSide.lean`).
  "W_symbols_interval and W_returnTime_symbols give σᵥ c = σᵤ c + increment 1." "The rotor conjunct of BlankReturnDataEq and parity_zero_of_rotor_add_one give evenness." In my
  reading: `W_symbols_interval Parity.blank (t u) (t v − t u) c` with `t u ≤ t v` (find the monotonicity of the
  return times in the library; `TurmiteLean/Parity/CornerAvoidance.lean` uses it for the same interval) and
  `W_returnTime_symbols` at `u` and at `v` give `lapIter v Parity.blank c = lapIter u Parity.blank c + increment 1`;
  `blankReturnDataEq_iff` gives the rotor conjunct (read its exact form at `ReturnDataBridge.lean` line 64); then
  `parity_zero_of_rotor_add_one (lapIter u Parity.blank c)`.
  "Apply return_column_symbol_flux_emod_four (Parity/VisitFluxHistory.lean:45) at L = 1 and reduce modulo two to compare the two south-edge counters." "At length one the upper counter remains in the formula and no boundary hypothesis is needed."
  In my reading, at `k = u`, `L = 1`, `j = c.1`, `y₀ = c.2`: the left side is the value of the actual symbol at
  `(c.1, c.2 + 0)` modulo 4, which `W_returnTime_symbols` turns into the value of `lapIter u Parity.blank c`; the
  right side is the counter at `⟨(c.1, c.2), Side.south⟩` PLUS the counter at `⟨(c.1, c.2 + 1), Side.south⟩`
  modulo 4 (the sign `(-1) ^ 1`); the even symbol makes that sum even, so the two counters have the same
  remainder modulo 2, which is the equality of the two `historyParity` values at `u` (both are `Fin 2` literals:
  `Fin.ext`). Mind the two spellings of the upper cell (`c.2 + ((1 : Nat) : Int)` in the identity,
  `c.2 + 1` in the target) and of the lower one (`(c.1, c.2)` and `c`). "An equivalent proof using the public local flux identities is welcome."
- **Route for F2.** "Use topRight_cell_shares_iff_visit and the accepted gap-three sharing, non-sharing and exclusive-alternative theorems in PlateauFirstContactVisitCount/ShortestGap.lean." So Visit(c) is first turned into
  the sharing statement by `(topRight_cell_shares_iff_visit u v ρ hu hv huv h hρ c hc).symm`, and the sharing
  statement into `OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩` by
  `topRight_cell_shares_iff_onGamma_succ`; its negation into `OnGamma (lapIter (u + ρ + 2) Parity.blank) ...` by
  `topRight_cell_not_shares_iff_onGamma_succ_succ`; the exclusive alternative is
  `topRight_cell_onGamma_succ_xor_succ_succ`. "By topRight_cell_south_support_side and labelDifference_zero_on_gamma, qS is off the origin curves from u through r inclusive."
  "If Visit holds, its first carrying lap is r + 1. If Visit fails, its first carrying lap is r + 2." "Use historyParity_blank_const_off_gamma on the half-open interval preceding the carrying lap, then stageCertificate_eq_history, gamma_label and originIter_eq at that lap."
  "Odd v and v = r + 3 make r even." In my reading: if qS lies on the origin
  curve of the lap `u + ρ + 1`, the laps `u, …, u + ρ` do not carry it, so its label at `u` is its label at
  `u + ρ + 1`, which is the origin label `originIter (u + ρ + 1) 0 = natParity (u + ρ + 1) = 1`; if it lies on the
  origin curve of the lap `u + ρ + 2` and not on that of `u + ρ + 1`, the laps `u, …, u + ρ + 1` do not carry it,
  and its label at `u` is `natParity (u + ρ + 2) = 0`. I ask for TWO private lemmas of this shape (name them as
  you like), which the docstrings and the later report can cite:

      for the hypotheses of TF2 and the prescribed c:
        Visit(c)   → historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 1
        ¬ Visit(c) → historyParity Parity.blank blank_blockAligned u ⟨c, Side.south⟩ = 0

  with Visit(c) written out as in TF2. "This gives the earlier label at qS in each case; use F1 to transfer it to qN and finish both directions." TF2 then follows from
  the two lemmas, TF1's second conjunct and a parity table (`1 ≠ 0` in `Parity`).
- **What must NOT be proved, stated or suggested.** No module asserts that a pair (u, v) with these hypotheses
  exists, nor that none exists; none asserts Visit(c), its negation, or a value of the north-edge label for a pair;
  none states or suggests (P3) or (P) (the commission: "Forcing odd north-edge history at every such pair (P3), proving Visit at all strict gaps (P), and establishing whether such a pair exists remain separate questions.");
  none formalises the general column count, and none states anything about base anchors, terminal pairs or
  reachability (the commission: "Leave the general column-count formalisation, base-anchor audit and terminal reachability for later."). Nothing of the audit's
  obstruction list or of its transport wording goes into a module (rule 8).

**D3 Documentation in the modules.** Each module opens with a docstring that says: new in the M2 milestone of
2026-12-10 on the north-edge history criterion at the shortest strict gap; what it formalises (F1, respectively F2,
of lines 125 to 128 of `docs/m2_strict_gap_visit_forcing_audit.md`, a paper audit: until this module nothing of
them was kernel-checked); that it changes no existing module, definition or theorem statement; what it proves, with
the exact times, the half-open footprint, the stage field, the tiling, both half-edges and the definition of the
history label as the parity of the actual counter at the return time written out; which hypotheses each theorem has
and which it does not have; how each proof goes, step by step, naming the helper of each step, the return index at
which each label is read and the tiling in which each connection holds; what it inherits (name the declarations)
and which private helpers of frozen modules it proves again; that each theorem is CONDITIONAL on its hypotheses and
that the module does not assert that such a pair of returns exists; what stays open or outside (the last note of
D2). Each public theorem has a docstring in plain words. Each private helper has a one-line docstring. End each
module with `#print axioms` for its public theorem. The later source scan rejects, ANYWHERE in a module (docstrings
and comments included): the words `sorry`, `admit`, `axiom` (singular), `native_decide`, `unsafe`,
`implemented_by` as whole words, and the substrings `#eval`, `#reduce`, `#compile`, `run_cmd`, `run_elab`,
`run_meta`, `builtin_initialize` and `set_option` (my reading of lines 108 and 109 of
`scripts/plateau_all_gap_sharing/check_outputs.py`; check it). In the code (comments and strings removed) it also
rejects `@[` and, ANYWHERE as a whole word, every declaration and command word that its header lists (`instance`,
`attribute`, `notation`, `macro`, `syntax`, `elab`, `opaque`, `partial`, `initialize`, `export`, `def`, `abbrev`,
`structure`, `inductive`, `class`, `deriving`, `infix`, `prefix`, `postfix` and their variants — so none of these
words may be used even as a local name); and it expects each `theorem` at the start of a line, after at most
`private`, followed by a name without a dot (a private helper is named `[A-Za-z][A-Za-z0-9_']*`, a public theorem
by its target short name). Check that reading too (the header of that file, its lines 8 to 34, and its lines 108 to
119). The stripper of that scan does not recognise character literals: use none.

## Phase 1 — the modules (the only repository change: two new files in one new directory)
0. Preflight, read-only: `date -u`; HEAD; `branch --show-current`; the status per rule 4 (expected 18 lines; among
   them the one line of the record); nothing staged (`diff --cached --name-only`, 0 lines); create `A` and
   `A/private`; `nice -n 19 lake env lean --version`. Log the clock.
1. Read the commission and `OPEN/*` in full; read `REPO/AGENTS.md` in full; read the record and the paper audit
   (rule 8; above all its lines 125 to 128 and its sections 2 and 3); read the modules that hold the declarations
   listed above, and whatever else you need (named files only; rule 7). Read the actual theorem statements; do not
   rely on the summaries in the audit or in this brief where a repository declaration exists.
2. THE MODULE OF F1. Create
   `/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean` and prove
   TF1. Compile one process at a time. When it is final:
   `nice -n 19 lake build TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory` with its output kept in
   `A/build_ColumnHistory.txt`; then the final module explicitly,
   `nice -n 19 lake env lean /Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean`,
   output in `A/lean_ColumnHistory.txt`. Record its sha256 in your log before you begin the second module.
3. THE MODULE OF F2. Create
   `/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean` and
   prove TF2, applying TF1. When it is final:
   `nice -n 19 lake build TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion`, output in
   `A/build_GapThreeCriterion.txt`; then `nice -n 19 lake env lean` on the final file, output in
   `A/lean_GapThreeCriterion.txt`. If you had to change the first module while working on this one, rebuild it as
   in step 2 under new output names and say so.
4. The repository build `nice -n 19 lake build`, output in `A/build_repository.txt` (start it in the BACKGROUND,
   rule 9; if Lake rebuilds inherited modules, let it finish and say so). The commission:
   "Build each new module explicitly and run the repository build serially on the M2." Record every warning verbatim; the final modules
   compile without warnings.
5. Conformance, by your own run and SEPARATELY WRITTEN (the commission: "Write independent Lean examples importing the new public theorems. Check the exact F1 type with u, v and c alone beyond its common hypotheses. For F2 check both directions, and as a contract example derive ¬Visit(c) ↔ hᵤ(qN) = 0. Include an example taking the witness of topRight_cell_ne_first_contact once and applying both theorems to that same c. Check that the right side of F2 reads the parity of the actual counter at qN at t(u). Capture the elaborated public signatures.";
   I write a second set of my own, which you will not see before yours is frozen): `A/conform.lean` imports
   `TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion` AND
   `TurmiteLean.Highways.PlateauTopRightCell.FirstContact` and, in a namespace of its own, writes the contracts
   FROM THE COMMISSION'S NOTATION — a local `abbrev TopRight (F : List Cell) (c : Cell) : Prop` that is the
   displayed conjunction, local abbreviations for t, F, σₘ, Tₘ and hₘ, for the half-edges qS and qN, and for the
   proposition Visit as the commission's section 1 writes it — and contains these `example`s, each closed by the
   published theorems applied to hypotheses, with anonymous-constructor plumbing and parity tables only:
   (i) F1 for a prescribed cell `c`, with `u`, `v` and `c` alone beyond its common hypotheses: the conjunction, and
   each conjunct on its own;
   (ii) F2 for a prescribed cell `c`: the equivalence; its forward direction as an implication from a SUPPLIED cell
   `z` and side `s` with the base connection from qS and the positive count (no other hypothesis on them); its
   reverse direction, from `hᵤ(qN) = 1` to the existential statement;
   (iii) THE NEGATED CONTRACT: `¬ Visit(c) ↔ hᵤ(qN) = 0`, derived from F2 and a parity table;
   (iv) THE BINDING EXAMPLE: for odd `u < v`, `BlankReturnDataEq u v`, `FirstSinglePass u v ρ` and
   `v = u + ρ + 3`, obtain the cell from `topRight_cell_ne_first_contact` ONCE and prove, for that very cell: its
   top-right conjunction, its one departure, both conjuncts of F1 at it, and F2 at it — the same `c`, the literal
   `⟨c, Side.south⟩` and the literal `⟨(c.1, c.2 + 1), Side.south⟩` in every conjunct;
   (v) THE COUNTER READING: `hᵤ(qN) = 1` is equivalent to
   `(W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).counters ⟨(c.1, c.2 + 1), Side.south⟩ % 2 = 1`
   (by the definition of `historyParity` at the variable index `u`), and F2 restated with that counter equation as
   its right-hand side;
   (vi) F1 in a context that also holds a ρ with `FirstSinglePass u v ρ` and a gap hypothesis, unused: once with
   `v = u + ρ + 2`, once with `v = u + ρ + 3`, once with `u + ρ + 3 < v` (F1 has no gap restriction); F2 with
   `BlankReturnDataEq (u + 2) (v + 2)` and with its negation as an additional, unused hypothesis (no slide outcome
   is assumed); F2 at `ρ = 0` under its own hypotheses `FirstSinglePass u v 0` and `v = u + 0 + 3` (no lower bound
   on ρ is assumed);
   (vii) the two propositions of `OPEN/targets_fixed.lean`, generated from that file by script and not retyped,
   as `example : <proposition> := @<name>`.
   Then, for each of the two theorems, `#check @<name>` twice, once plainly and once under
   `set_option pp.proofs true in` (the plain form prints the proof argument of `returnTime` as `⋯`), and
   `#print axioms <name>`. Run
   `nice -n 19 lake env lean /private/tmp/claude-501/s/287161708042/scratchpad/neh/conform.lean` with the output in
   `A/conform_out.txt`. Allowed dependencies: `propext`, `Classical.choice`, `Quot.sound` only.
6. Inventory by defining module, by your own run (the commission: "Inventory every new proof-module constant, including private and generated declarations, by exact kernel identity, kind and defining module."):
   `A/inventory.lean` imports the module of F2 and lists, sorted, every constant of the environment whose DEFINING
   MODULE is one of the two new modules (private and generated auxiliary constants included), each with its kind
   (theorem, definition, ...), its module and whether it is private — the technique of
   `scripts/plateau_all_gap_sharing/KernelAudit.lean`. Output `A/inventory_out.txt`. Report the total, the count
   per module, the public names (exactly two expected: one and one), the kinds, and EVERY constant whose name does
   not lie in the namespace or is generated: the later audit must know them.
7. Scans by script, output `A/scan.txt`: the modules contain none of the tokens of D3's last sentences; list every
   `decide`, `rfl`, `simp`, `omega` call whose goal mentions a numeral index or time of `lapIter`, `visitCount`,
   `returnTime`, `walkFootprint`, `tiling`, `historyParity`, `W` or a counter — there should be none (the numerals
   of the statements and routes are the offsets 1, 2 and 3 added to the variable index `u + ρ`, the visit-count
   bound 0, the coordinate offset 1 of the north neighbour, the column length 1, the moduli 2 and 4 and the
   parities 0 and 1, which are not concrete indices or times) — each with its line and what it proves.
8. State check, read-only: the status per rule 4 (expected 19 lines: the 18 of step 0 and the new directory);
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks diff --stat` (empty: no tracked file changed);
   nothing staged; `shasum -a 256 -c /private/tmp/claude-501/s/287161708042/scratchpad/baseline_neh/tracked.sha256`
   with its output in a file under `A` and the count of lines ending `: OK` (expected 11,732) and of other lines
   (expected 0) in your log.

## Later phases (do NOT start them; each needs my go-ahead)
A focused driver for the new declarations under a new folder of `scripts/` (signatures and the contract examples;
an inventory by defining module with exact kernel identities and dependencies, compared with an independent
inventory from the compiled environment; the source scan), modelled on `scripts/plateau_all_gap_sharing/`; the
exporter and nanoda check of the full dependency closure from an isolated final-source snapshot with the valid,
ill-typed, forbidden-dependency and public-target proof-body mutation controls (run by the session; you run no
build while it runs); ONE run each of the seven inherited drivers and of the new one, serially, each into a
genuinely fresh destination, with the 44 inherited outputs compared byte for byte against their baseline blobs;
then the report (with the commission's two corrections to the paper audit) and the evidence, each text read
adversarially by the other party before anything is placed; ONE local commit of explicit paths. Keep your logs so
that each file's maker can be named.

## Hand-back 1 (through your final message; concise; findings as TEXT here, in no file)
First line `PHASE 1 COMPLETE: both modules compiled; nothing staged` or `STOPPED: ...`. Then, each on its own: each
module (lines, bytes, sha256, its import list); what compiled, with times and every warning; the repository build's
last line; conformance (the examples of step 5, all accepted or which not; the `#check` outputs verbatim); the
dependencies printed by `#print axioms` for each theorem; the inventory (total, per module, the two public names,
every private helper with its statement in one line, every generated constant, every constant outside the
namespace); for F1, WHERE (module lines, helper names) each step of the commission's route is carried out — the
single departure, the symbol at `v` as the symbol at `u` plus one increment, the rotor conjunct, the evenness, the
column identity at length one with the exact cells and sides of its two counters, the reduction modulo two — AT
WHICH RETURN INDEX EACH SYMBOL, COUNTER AND LABEL IS READ; for F2, WHERE each step is carried out (the turn from
Visit to the sharing statement and to the origin curves of the laps `u + ρ + 1` and `u + ρ + 2`; the laps that do
not carry qS, with the interval of each use of `historyParity_blank_const_off_gamma`; the label at the carrying
lap and the parity of its index; the transfer to qN by F1; both directions of the equivalence), the exact
statements of the two private lemmas on the label at qS, which private helpers of `SouthSide.lean` and
`ShortestGap.lean` you proved again and whether you changed them, and whether TF1 or one of its helpers takes ρ or
a gap hypothesis (none should); where a proof departs from the commission's route, and why; every use listed by
the scan of step 7; anything of a target not achieved exactly as fixed, with the first missing implication as a
Lean proposition and the strongest checked result; any design objection (D1 and D2 above all: two modules in a new
directory, the theorem names, the absence of definitions, and whether you read the inherited drivers as I do); any
note of this brief that is wrong; anything in the commission that this brief gets wrong; every failure, rerun,
breach and harness display with its clock reading — count your messages with more than one tool call, your
commands with a relative repository path and your commands with a second `cd` before you write `none`; whether
your context was compacted, with the clock reading you logged; what you did NOT do.
