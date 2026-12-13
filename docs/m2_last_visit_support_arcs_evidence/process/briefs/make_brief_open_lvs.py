#!/usr/bin/env python3
"""Orchestrator (lvs, commission BA): generate the opening brief (Phase 1, the two Lean modules). Every quotation of
the commission goes through q(), which asserts that it occurs in the frozen copy. Writes one file (must not exist).
usage: python3 -I make_brief_open_lvs.py <out>"""
import hashlib, os, pathlib, sys
out = sys.argv[1]; assert not os.path.exists(out)
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
C = (SP / 'review_lvs/commission_lvs_source_copy.txt').read_text(encoding='utf-8')
assert hashlib.sha256(C.encode()).hexdigest() == 'ddc4e60012ffb55e71eb2356243ce08d05c1f894094a2dd971b7b65cb981d8fe'
NQ = [0]
def q(s):
    assert s in C, 'NOT IN COMMISSION: ' + s
    NQ[0] += 1
    return '"' + s + '"'
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
BR = 'lean/m2-last-visit-two-support-arcs-2026-12-12'
D = 'TurmiteLean/Highways/PlateauLastVisitSupportArcs'
NS = 'TurmiteLean.Highways.PlateauLastVisitSupportArcs'
SP_ = str(SP)
T = f'''# Brief — M2: last visit to the top-right cell and exclusion of two support arcs (branch `{BR}`): Phase 1 (the two Lean modules)

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_lvs.txt` (93 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of an
existing Lean source, definition or theorem statement, a change of a verifier or of one of its drivers, a change of
the default branch, or any network use.

The commission asks for four public Lean theorems (its sections 1 and 2: A, B and C at every pair of odd returns
with equal return data, for a prescribed top-right footprint cell; D at the shortest strict gap v = u + ρ + 3, for
every cell of the lattice), contract examples and a report that supersedes three wordings of the previous paper
audit (its section 3), their verification, and one additions-only local commit (its section 4). THIS PHASE IS THE
TWO LEAN MODULES ONLY, with your own conformance examples, an inventory and scans. Do not draft the report now, and
write no driver.

The commission's first paragraph reports an independent review ({q("The independent review accepts the main paper deductions at a3d09ee7552b9c49e2bb9e47fb9b5db48547c471, sole parent 757cc56e45ef3dccad6243ed64e2ae40917d91c4, with three wording corrections below.")}).
You do not have that review's text: you have this sentence and the commission, which states its argument for D and
the three corrections in the author's words. The commission also says: {q("Treat its new deductions and the review argument in §2 below as proof proposals to check.")}
So the audit's deductions and the commission's routes are PROPOSALS: the kernel decides. And: {q("At each shortest-gap tuple the remaining P3 question is whether admissibility forces k even.")} {q("Neither the parity formula nor the support exclusion alone settles P3.")} {q("Make no existence claim about admissible pairs.")}
Nothing in this milestone claims otherwise: all four theorems are conditional, and none asserts that a pair of
returns with these hypotheses exists.

## Paths
- `WT` = `{WT}` (THE ONLY WRITABLE PROJECT TREE: a linked git worktree that I created for this commission, on the
  new branch `{BR}`; HEAD is `a3d09ee7552b9c49e2bb9e47fb9b5db48547c471`, the commission's baseline; its one parent
  is `757cc56e45ef3dccad6243ed64e2ae40917d91c4`; `lean-toolchain` is `leanprover/lean4:v4.34.1`). The commission:
  {q("Use a fresh local proof branch at the exact accepted commit in an isolated linked worktree for this commission.")} {q("Use only tracked baseline sources and the new milestone files for the proofs and builds.")}
- `ORIG` = `/Users/liamwelsh/Claude/turmite-lean`, THE ORIGINAL CHECKOUT, is UNTOUCHABLE FOR YOU: no read, no
  listing, no `cd`, no `git -C` on it, no hashing, nothing. Another party is working there ({q("Other work is present in the original checkout.")} {q("Leave the original checkout, branch selection, index and build products alone.")}).
  Whatever the commission asks about the original checkout (its private baseline) is MY task.
- `SP` = `/private/tmp/claude-501/s/287161708042/scratchpad`
- `A` = `SP/lvs` (YOUR scratch; it does not exist yet: create it). `OPEN` = `SP/lvs_inputs_open` (read-only: this
  brief; `commission_lvs.txt`, the author's 93 lines extracted by script from the session record, sha256
  `ddc4e60012ffb55e71eb2356243ce08d05c1f894094a2dd971b7b65cb981d8fe`; `targets_fixed.lean` (123 lines) with its
  output `targets_fixed_out.txt` (106 lines); `lean_files_no_replay.txt`, the 341 tracked Lean files of the library
  outside the six closed modules, as paths relative to `WT`: the root `TurmiteLean.lean` and 340 files under
  `TurmiteLean/`).
- `B` = `SP/baseline_lvs` (read-only hash lists of `WT` taken before any work). In this phase you use ONE of its
  files: `tracked.sha256` (12,380 files, paths relative to `WT`). You do not open its other files.
- Every other folder under `SP` is mine or belongs to an earlier milestone: do not list, read or write there.
  Your texts are to be written from the sources, not from my notes.
- Your shell starts in a folder that the desktop app made under `/Users/liamwelsh/Claude/Turmites/`. Write nothing
  there and read nothing there (rules 1 and 6).

## Rules (each applies from your first tool call; a breach is logged at once in `A/conduct.txt` and reported)
1. Every Bash command begins `cd {WT} && `. No other `cd` anywhere in a command, not in a subshell, not inside
   `$(...)`, not as a no-op, not inside a script of yours. Absolute paths everywhere (Read, Write and Edit included;
   also inside commands and inside the log text a command appends: write `{WT}/TurmiteLean/...`, never
   `TurmiteLean/...`, in anything a command touches — the ONE exception is a Lean module NAME given to
   `lake build`). In zsh never name a shell variable `path`, and write `${{VAR}}` before a colon.
2. ONE tool call per message. Never two — not for Reads, not for Edits of your own files. Count before you send. (In
   earlier milestones subagents broke this rule, each time harmlessly and each time found by my script audit of the
   record; it broke most often right after a context compaction.)
3. `python3 -I` only. Your own scripts may read, compare, hash, count, search and write under `A` (and the two new
   files this brief names under `WT`). They start no other process. They do TEXT processing only: no script of
   yours computes a lap, a stage, a walk, a footprint, a tiling, a curve, a visit count, a counter, a history label
   or any other object of the turmite.
4. Git only as `git -C {WT} ...`, written out in full (never by another path to the git program, never on `ORIG`),
   with `--no-optional-locks` directly after the repository path for `status` and every `diff`. Git is READ-ONLY in
   this phase and in every later phase except the two writing commands that the commit phase will name:
   `status --porcelain`, `diff`, `diff-tree`, `log`, `ls-files`, `ls-tree -r`, `rev-parse`, `rev-list`, `cat-file`,
   `show`, `hash-object` WITHOUT `-w`, `branch --show-current`, `branch -r --contains`. No add, commit, stash,
   switch, checkout, restore, reset, clean, branch change, config, tag, check-ignore, write-tree, worktree. Never an
   e-mail placeholder (`%ae`, `%ce`, `%aE`, `%cE`) or a bare `--format=fuller`. Pathspecs given to git are absolute
   paths too. In `WT` the status holds only this milestone's own entries (the author's private untracked files and
   the other party's files exist only in `ORIG`, which you never touch), so you may display it.
5. NO NETWORK: no ssh, scp, rsync, curl, wget, git fetch/pull/push/clone, no package installs, no toolchain download.
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd,
   git, find, write (the commission: {q("Keep Turmites and vant-hunts read-only.")}; nothing in this milestone needs them).
   `WT/AGENTS.md` names three manuscripts in those trees as mathematical references: this milestone's specification
   is in `WT` (rule 8), so you do not open them. `AGENTS.md` also calls `turmite-lean/` the only writable project
   directory; for this commission the author authorises the worktree ({q("A fresh directory under /Users/liamwelsh/.codex/worktrees/<unique-name>/turmite-lean is authorised for that purpose.")}).
   Nothing else under `/Users/liamwelsh/.codex/` and nothing under `~/.claude` is read, listed, written or executed
   by you; nothing under the harness's `tasks/` or `tool-results/` folders is opened.
7. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them. NEVER a wildcard or a directory in any content command
   (grep, sed, cat, wc, head, awk, a Python walk) over `TurmiteLean/` or one of its folders: name files one by one,
   taking names from `OPEN/lean_files_no_replay.txt`. Read an inherited Lean file with the Read tool; a search is a
   `/usr/bin/grep -n` over ONE named file per command. Importing a module whose import chain passes through a closed
   module is fine (Lean loads the compiled file; nobody reads the source).
8. In `WT` outside the Lean sources you read IN THIS PHASE exactly these files, each by its full name, with no
   listing or search of any folder: `AGENTS.md` (99 lines, in full, step 1; the commission: {q("Read AGENTS.md.")});
   under `docs`: `m2_last_visit_support_arcs_instruction_verbatim.md` (the commission's record, 106 lines; line n of
   the commission is its line n + 13); `m2_p3_north_edge_history_forcing_audit.md` (152 lines; the paper audit; the
   commission: {q("Read docs/m2_p3_north_edge_history_forcing_audit.md §§3 and 6.")} — its lines 124 to 137 hold the proposed
   statement of A). Under `scripts`: `plateau_north_edge_history/KernelAudit.lean` (82 lines; the inventory
   technique, step 6) and `plateau_north_edge_history/check_outputs.py` (527 lines; its header, lines 8 to 34, and
   its token lists, lines 108 to 120, which a later source scan of your modules will apply with FOUR target names in
   place of its two). Nothing inside any `WT/docs/*_evidence` folder or any other folder under `WT/docs` is opened,
   listed or searched, no other file under `WT/docs` is opened, and no search list is built from a git filter that
   can reach `docs/`. All these files are FROZEN: read, never changed. The audit is read as the paper source of the
   proposals only: its three wordings that the commission supersedes (section 3) are the business of a later phase,
   and nothing of its anchors, zero cases or visit-count table goes into a module.
9. Lean and Lake: run them only with `WT` as working directory; check `lake env lean --version` once and log it
   (expected: version 4.34.1). No toolchain or dependency change, no `lake update`, no `lake clean`, no `elan`
   command. ONE build or checker process at a time, ALWAYS as `nice -n 19 ...`; never start a second while one
   runs. A run that may take longer than about two minutes is started with the Bash tool's BACKGROUND option, its
   output redirected by the command itself into a file under `A`, with a line holding the exit status and `date -u`
   written by the same command line when it ends; between such a launch and the harness's completion notice: NO
   Bash command at all (text work with Write, Edit and Read on your own files is allowed). In this phase you run
   ONLY: `lake env lean --version`, `lake build {NS}.LastVisit`, `lake build {NS}.SupportArcs`,
   `lake env lean <one file>` and, once at the end, the repository build `lake build`. You do NOT run
   `scripts/verify_parity.sh`, another verifier script, an exporter or nanoda.
10. The commission's exclusions, to the letter. No `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`,
    `implemented_by` (the commission: {q("Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts.")}).
    {q("No stage evaluation anywhere, including scratch, #eval or #reduce. No empirical runs, trajectory replay, simulation, Golly, M5 work or Addendum 4.")} So: no `#eval`, no `#reduce`, scratch probes
    included; all reasoning symbolic, at the VARIABLE indices u, v, ρ, k, m. No module, probe or scratch calculation
    constructs or evaluates a concrete stage — no `decide`, `rfl`, `simp`, `omega` or `norm_num` whose goal
    evaluates a lap, a field `lapIter n ...`, a visit count, a history label, a counter, a return time, a walk, a
    footprint, a tiling or a curve at a concrete numeral index or time. Allowed: symbolic induction; arithmetic on
    indices, offsets, times, visit counts, counters and cell coordinates; finite case tables over symbols, parities,
    rotors, tiles and sides (as the existing `cases t <;> cases s <;> decide` lemmas do); offsets added to the
    variable indices; definitional unfolding of a definition at a variable index.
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
    output you saw at that moment (display your log before you quote a clock reading from it; write the DATE with
    every time: this milestone began on 2026-12-12 and runs past midnight GMT). Say `kernel-checked by the pinned
    Lean` only of what `lake`/`lean` compiled without error in your own run. `All`, `every`, `only`, `none` and
    counts are exhaustive claims that you have checked as such. Say which party did what; no blanket sentence about
    conduct.
16. STOP and hand back (first line `STOPPED: ...`) if: the commission and this brief conflict on something material;
    a fixed statement (D2) is false, cannot be proved as written, or does not elaborate as written; a proof would
    need a hypothesis beyond those in its fixed statement; a proof would need a concrete-stage evaluation (rule 10);
    anything would require changing an existing definition, theorem statement, module or script. In that case say
    precisely which implication is missing, as a Lean proposition, and what you did prove (leave the proved part in
    the module, compiling); do not weaken a statement yourself, and do not add a hypothesis yourself. If some of the
    four targets are proved and others are not, that is a hand-back of this kind, not a failure to hide.

## What the orchestrating session established before you (read-only; nothing proved)
- Starting point, by my checks of 2026-12-12 23:51:05 to 2026-12-13 00:00 GMT: `WT` was created at 23:51:36 GMT on
  2026-12-12 as a fresh checkout of the baseline; at 23:59:55 GMT its status held ONE line, the record
  `docs/m2_last_visit_support_arcs_instruction_verbatim.md` (106 lines; its last 93 are the commission), which I
  placed at 23:58:06 GMT and which is the only change in the tree so far; nothing staged; no tracked file changed;
  12,380 tracked paths. Nothing of this milestone or of the two previous ones is pushed.
- BUILD PRODUCTS. A fresh worktree has none, so I built from the tracked baseline sources in `WT`: the repository
  build `lake build` (2026-12-12 23:52:05 to 23:53:12 GMT, exit 0, `Build completed successfully (35 jobs).`) and
  `lake build TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion` (23:53:22 to 23:55:34 GMT, exit 0,
  `Build completed successfully (197 jobs).`). So `WT/.lake/build` (ignored by git) holds the compiled accepted
  module of F2 and everything it imports. If one of your modules imports a library module outside that closure,
  Lake compiles it from its tracked source when you build: let it, and say so. The root `TurmiteLean.lean` holds no
  line with `Highways`: the repository build does not compile the Highways modules, which is why each new module is
  also built by name.
- WHERE THE MODULES GO, and why (my reading; tell me if you read the scripts differently). The commission has
  eight inherited drivers run on the final tree and their outputs compared byte for byte with baseline blobs, and
  the commit is additions-only. By my search of the eight driver scripts for `Highways` (2026-12-12 23:58 GMT):
  `scripts/verify_parity.sh` names the four directories `Plateau`, `PlateauSeparation`, `PlateauFirstContact` and
  `PlateauTerminalSliding` (its 42 lines holding `Highways` name no other directory of `TurmiteLean/Highways`);
  each of the seven focused drivers names exactly one directory, its own (`PlateauSlideFailure`,
  `PlateauTopRightCell`, `PlateauLowerRowSeparation`, `PlateauSouthSupportSide`, `PlateauFirstContactVisitCount`,
  `PlateauAllGapSharing`, `PlateauNorthEdgeHistory`). So a new file inside an existing directory of a focused
  driver could change that driver's outputs; the new modules go into a NEW directory beside the existing ones,
  `{D}/`, which is outside every inherited scan. This is how I read the commission's
  {q("In fresh sibling modules give the following four targets public Lean statements with descriptive names.")} Do NOT put a
  file into an existing directory.
- `OPEN/targets_fixed.lean` states the four targets of D2 and two contract statements (E1, E2) as propositions
  under `#check`; it defines nothing. I ran it (`nice -n 10 lake env lean`, 2026-12-12 23:55:54 GMT, exit 0, empty
  standard error; output `OPEN/targets_fixed_out.txt`): all six ELABORATE against the baseline. Nothing in it is
  proved, and I have not tried to prove any of it in Lean. I compared A with the audit's lines 125 to 137: the same
  statement, with the audit's arguments written as premises.
- The declarations that the commission names or that the statements use, as my reading of this round found them
  (file and line of the declaration's first line, displayed between 2026-12-12 23:52 and 2026-12-13 00:00 GMT;
  check each before you rely on it; I read the passages named in the commission's record header):
  - `TurmiteLean/Parity/Lap.lean` (230 lines): `OnGamma` (27), `gammaIndicator` (59), `visitCount` (70: the sum of
    the origin-curve indicators of the two ENTRY sides `(entryPair (oddColour x)).1` and `.2`), `lapSymbols` (84:
    `fun x => σ x + increment (visitCount σ x)`), `Exchanged` (92: `rotorOf (lapSymbols σ x) ≠ rotorOf (σ x)`),
    `exchanged_iff` (153; the line the commission cites for the double pass), `exchanged_of_double` (164),
    `exchanged_single_iff` (167: for `visitCount σ x = 1`, `Exchanged σ x ↔ parity (σ x) = 1`),
    `visitCount_zero_iff` (183: zero visits iff no side of the cell lies on the origin curve).
  - `TurmiteLean/Parity/Symbols.lean` (124 lines): `increment` (43), `add_increment_zero` (48), `rotorOf_add_two`
    (54), `rotorOf_add_one` (58), `switchRotor_ne` (63), `entryPair` (84), `arcEntry` (87).
    `TurmiteLean/Parity/Transport.lean` (186 lines): `natParity` (78), `natParity_succ` (80), `originIter_eq` (87);
    it also defines `lapIter` (57) and `visitedIter` (61). `TurmiteLean/Parity/DecisionDomains.lean` defines
    `GammaCells` (45: `GammaCells j x` is `GammaCell (lapIter j σ₀) x`) and `historyParity` (269).
  - `TurmiteLean/Parity/Companions.lean` (131 lines): `GammaCell` (38), `gammaCell_iff` (43:
    `GammaCell σ x ↔ 0 < visitCount σ x`).
  - `TurmiteLean/Parity/ContactIndex.lean` (197 lines): `LastContact` (47; a whole COMPONENT's last contact, not
    the object of this milestone), `visited_gammaCells` (64: a cell visited at stage i was a cell of the origin
    curve of some lap j < i), `exists_greatest_below` (102).
  - `TurmiteLean/Parity/ContactParity.lean` (254 lines): `historyParity_succ_gammaCell` (137): for a cell `w` of
    the origin curve of lap `j` (`GammaCells σ₀ j w`) and ANY side `s`,
    `historyParity σ₀ hb (j + 1) ⟨w, s⟩ = if Exchanged (lapIter j σ₀) w ∨ OnGamma (lapIter j σ₀) ⟨w, s⟩ then natParity (j + 1) else natParity j`;
    no oddness of `j`.
  - `TurmiteLean/Parity/History.lean` (187 lines): `W_visited_iff` (84), `stageCertificate_eq_history` (109).
    `TurmiteLean/Parity/Returns.lean` (270 lines): `W_returnTime_symbols` (199), `W_returnTime_visited` (203),
    `W_returnTime_counters` (207). `TurmiteLean/Parity/NonRepetition.lean` (278 lines): `walkFootprint` (58).
    `TurmiteLean/Parity/ReturnDataBridge.lean` (175 lines): `BlankReturnDataEq` (57), `blankReturnDataEq_iff` (64;
    read the exact form of its visited-set and rotor conjuncts there).
  - `TurmiteLean/Parity/AdmissibleChange.lean` (357 lines): `AdmissibleChange` (63; its fields `arc_constant`,
    `cross_consistent`, `unvisited_zero`, `gamma_zero`), `changeMask` (78: the two entry sides carry DIFFERENT
    changes), `changeMask_iff` (89), `not_changeMask_of_both` (107), `AdmissibleChange.constant_on_connected` (146).
  - `TurmiteLean/Highways/PlateauSeparation/Shadow.lean` (218 lines): `labelDifference` (51; the sum of the history
    labels at the two returns), `returnMask` (55: `changeMask (labelDifference i j)`), `labelDifference_admissible`
    (59).
  - `TurmiteLean/Highways/PlateauFirstContact/Contact.lean` (195 lines): `SinglePass` (52), `FirstSinglePass` (57).
    `.../Bounds.lean` (254 lines): `parity_one_ne_zero` (62), `historyParity_blank_const_off_gamma` (69: if `p`
    lies on none of the origin curves of the stage fields at `i + m` with `m < n`, the label of `p` at `i + n`
    equals the label at `i`), `labelDifference_zero_on_gamma` (93: for every `k ≤ τ` and every half-edge on the
    origin curve of `lapIter (i + k) Parity.blank`, the label difference is 0).
  - `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean` (505 lines): the PRIVATE helpers
    `history_label_succ` (259), `onGamma_succ_or_succ_succ` (272) and `onGamma_succ_xor_succ_succ` (303; its
    statement and proof run to line 338): for the shortest-gap hypotheses and ANY half-edge `q` with
    `labelDifference u v q = 1`, `q` lies on exactly one of the origin curves of the laps `u + ρ + 1` and
    `u + ρ + 2`; its inner step `hoff` shows that the laps `u, …, u + ρ` do not carry `q`.
  - `TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean` (231 lines): F1,
    `topRight_cell_even_and_south_history_eq_north_history` (206; arguments `u v hu hv huv h c hc`; conclusion
    `parity (lapIter u Parity.blank c) = 0 ∧ historyParity ... u ⟨c, Side.south⟩ = historyParity ... u ⟨(c.1, c.2 + 1), Side.south⟩`).
    `.../GapThreeCriterion.lean` (256 lines): F2, `topRight_cell_visit_iff_north_history_odd_of_gap_three` (225;
    arguments `u v ρ hu hv huv h hρ (hgap : v = u + ρ + 3) c hc`).

## Design decisions (mine; if your analysis shows one is wrong, say so with evidence — do not deviate silently)
**D1 Destination.** A new directory `WT/{D}/` with exactly TWO modules, both in namespace `{NS}` (EVERY new
declaration, helpers included, lives in this namespace, so that the later inventory by defining module can
recognise it):
- `LastVisit.lean` — the commission's section 1: the theorems TB, TC and TA (in whatever order the proofs need;
  the commission: {q("One route proves B and C first.")}) and their private helpers; it applies the accepted F1;
- `SupportArcs.lean` — the commission's section 2: the theorem TD and its private helpers.
Neither module imports the other (D does not use the cell c, and A to C do not use the gap). So the public names
are reached by TWO imports, `import {NS}.LastVisit` and `import {NS}.SupportArcs`. Each module imports the existing
modules it needs and nothing more. Private helpers of frozen modules cannot be reached from another module, so the
ones you need are proved again privately (the commission, of the private `onGamma_succ_xor_succ_succ`:
{q("Derive any required helper in the new module using accessible declarations.")} {q("The public top-right specialisation alone has insufficient scope.")}).
`TurmiteLean.lean`, every existing module, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` stay
unchanged; no aggregator module, no third module.

**D2 The fixed statements and the public surface.** `OPEN/targets_fixed.lean` is the specification. Prove its
first four `#check`ed propositions as the theorems

    topRight_cell_north_history_eq_natParity_last_pass        (TA, in LastVisit.lean)
    topRight_cell_last_pass_exchanged                         (TB, in LastVisit.lean)
    topRight_cell_side_history_eq_natParity_last_pass         (TC, in LastVisit.lean)
    not_both_entry_sides_support_of_gap_three                 (TD, in SupportArcs.lean)

each with the proposition's binders and hypotheses as arguments in the same order and with the bound names of the
file in the conclusion, so that `@<name>` has exactly the checked proposition as its type.
- TA: the commission says {q("Prove topRight_cell_north_history_eq_natParity_last_pass exactly as proposed in the audit, lines 124–137:")}
  so its signature is the audit's lines 125 to 137 CHARACTER FOR CHARACTER (arguments `(u v : Nat) (hu : u % 2 = 1)
  (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (c : Cell) (hc : ...)`, conclusion `∃ k, k < u ∧ ...`).
- TB and TC: the same seven arguments as TA, then `(k : Nat)` and ONE hypothesis holding the commission's Last(k)
  as the written-out conjunction
  `(hk : k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧ (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0))`
  (the commission gives Last(k) as that conjunction and says {q("Write its three clauses out in the contracts.")}; the
  hypothesis on c is one conjunction in F1 too). TB's conclusion: `Exchanged (lapIter k Parity.blank) c`. TC's
  conclusion: `∀ s : Side, historyParity Parity.blank blank_blockAligned u ⟨c, s⟩ = natParity (k + 1)`.
- TD: `(u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
  (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3) (x : Cell)` — the order of the public theorems of
  `ShortestGap.lean` — with the conclusion
  `¬ (labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = 1 ∧ labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = 1)`.
Write `Parity.blank` where the file does and the two times as
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport u` and `... v`, in full.

These four are the ONLY public declarations. Every helper is a `private theorem`. The modules contain NO `def`,
`abbrev`, `instance`, `structure`, `notation`, `macro`, `syntax`, `attribute` or `set_option` command (each would
add declarations to the inventory or is rejected by the later scan). In particular the commission's Last(k), qS,
qN, t, F, σₘ, hₘ, r and δ get NO definition of their own: the public statements carry them written out (the
commission, of Last: {q("Use the following abbreviation only to read this prompt.")}). If a proof seems to need more
heartbeats, split it into helpers instead.

Notes on the specification (mine; check each, and tell me if one is wrong):
- **Scope of A, B and C.** The commission: {q("For all three, use F1's full scope without ρ, FirstSinglePass, a gap condition, a slide hypothesis or terminality.")}
  {q("A supplies its own witness.")} {q("B and C apply to any qualifying k without assuming exchange, the history value or passage through a specified side.")}
  So TB and TC have exactly F1's hypotheses plus `k` and Last(k); no hypothesis that the lap k exchanges c, no
  value of a label, no hypothesis that qS or qN lies on the origin curve of lap k. An offset or a first single
  pass that a proof needs is obtained INSIDE the proof (F1 is applied as it stands).
- **Last(k) is about the CELL c.** The commission: {q("Last(k) concerns visits to the cell c.")} {q("The existing LastContact concerns an entire component.")}
  {q("The final lap visiting c can use the south side even if no earlier lap carried qN.")} Do not route the proof through
  `LastContact`, and do not assume that an earlier lap carried a named side.
- **Route for B, C and A — the commission's, step by step; where you depart from it, say where and why.**
  {q("Footprint membership, W_visited_iff, W_returnTime_visited and equal visited sets put c in the visited set at u.")}
  {q("Use visited_gammaCells and exists_greatest_below (Parity/ContactIndex.lean:64,102) with gammaCell_iff to obtain k.")}
  {q("Zero visits on k < m < u preserve the symbol from k + 1 to u.")} {q("F1 (PlateauNorthEdgeHistory/ColumnHistory.lean:206) gives evenness at u.")}
  {q("A single pass at k must therefore start on an odd symbol, and a double pass exchanges automatically (Parity/Lap.lean:153).")}
  {q("Use historyParity_succ_gammaCell (Parity/ContactParity.lean:137) and historyParity_blank_const_off_gamma (PlateauFirstContact/Bounds.lean:69) for all four sides.")}
  {q("Account for the empty intervening interval k + 1 = u.")} {q("Obtain A using the south instance and F1 at the same c.")}
  {q("The formula concerns the actual counters at t(u).")} In my reading: for B, the symbol of c at the stage `m + 1` is
  `lapSymbols` of the stage field at `m` (find the step lemma of `lapIter`), so with zero visits on k < m < u the
  symbol at u is the symbol at k plus `increment (visitCount (lapIter k Parity.blank) c)`; F1's first conjunct
  makes it even; a visit count of 1 then forces an odd symbol at k (`exchanged_single_iff`), and a visit count of 2
  exchanges (`exchanged_of_double`). For C, `historyParity_succ_gammaCell` at `j = k` with B gives `natParity (k + 1)`
  on every side at `k + 1`; from `k + 1` to `u` no side of c lies on an origin curve (`visitCount_zero_iff`), so
  `historyParity_blank_const_off_gamma (k + 1) (u - (k + 1))` carries the value to u (at `k + 1 = u` the interval
  is empty). For A, the witness comes from the visited set at u as the commission says, C at `Side.south` gives the
  label of qS, and F1's second conjunct transfers it to qN.
- **Scope of D.** The commission: {q("This is global over the lattice.")} {q("Omit c and its top-right hypothesis entirely.")}
  {q("Allow both slide outcomes, every admissible ρ, either history value, and both possibilities for whether the two arcs lie on the same base curve.")}
  {q("In particular, assuming returnMask u v x would make this target trivial and would lose the case at issue.")} So TD has no hypothesis on
  `x` at all, no lower bound or parity hypothesis on ρ, and no hypothesis on `BlankReturnDataEq (u + 2) (v + 2)`.
- **Route for D — the commission's argument, which it asks you to CHECK.** {q("For any fixed half-edge with δ = 1, labelDifference_zero_on_gamma (Bounds.lean:93) excludes carriage on every lap u through r inclusive.")}
  {q("The remaining laps before v are r + 1 and r + 2.")} {q("The actual history update forces carriage on exactly one of those two.")}
  {q("Apply this to both fixed entry sides under the negated conclusion.")} {q("Each contributes exactly one visit across the interval, including when both contribute on one lap.")}
  {q("Thus σᵥ x = σᵤ x + increment 2, contradicting rotor equality by rotorOf_add_two and switchRotor_ne.")} {q("Keep the counts in Nat until passing to the symbol increment.")}
  {q("The earlier not_changeMask_of_both establishes cancellation in the mask and by itself leaves the simultaneous-support case open.")}
  In my reading: with δ = 1 on both entry sides, the visit counts of x are 0 on the laps u, …, r, and the two
  counts on the laps r + 1 and r + 2 sum to 2 (as natural numbers: 2 + 0, 1 + 1 or 0 + 2); the symbol of x at v is
  then its symbol at u plus `increment 2`, and the rotor conjunct of `blankReturnDataEq_iff` is contradicted.
- **What must NOT be proved, stated or suggested.** No module asserts that a pair (u, v) with these hypotheses
  exists, nor that none exists; none asserts that the k of A is even, or odd, at any pair; none states or suggests
  P3; none says that a cell with one support arc exists; none formalises what the commission leaves for later
  ({q("Leave the full visit-count classification, longer-gap forcing, general column-count formalisation, base-anchor and terminal reachability audits for later.")}).

**D3 Documentation in the modules.** Each module opens with a docstring that says: new in the M2 milestone of
2026-12-12 on the last visit to the top-right cell and the exclusion of two support arcs; what it formalises (for
`LastVisit.lean`: the lemma proposed at lines 124 to 137 of `docs/m2_p3_north_edge_history_forcing_audit.md`, a
paper audit, and the two consequences its §3 derives on paper; for `SupportArcs.lean`: an argument stated in the
commission of this milestone; until these modules nothing of either was kernel-checked); that it changes no
existing module, definition or theorem statement; what it proves, with the exact times, the half-open footprint,
the stage fields, the entry sides and the definition of the history label as the parity of the actual counter at
the return time written out; which hypotheses each theorem has and which it does not have; how each proof goes,
step by step, naming the helper of each step and the stage index at which each symbol, visit count and label is
read; what it inherits (name the declarations) and which private helpers of frozen modules it proves again; that
each theorem is CONDITIONAL on its hypotheses and that the module does not assert that such a pair of returns
exists; what stays open or outside (the last note of D2). Each public theorem has a docstring in plain words. Each
private helper has a one-line docstring. End each module with `#print axioms` for each of its public theorems. The
later source scan rejects, ANYWHERE in a module (docstrings and comments included): the words `sorry`, `admit`,
`axiom` (singular), `native_decide`, `unsafe`, `implemented_by` as whole words, and the substrings `#eval`,
`#reduce`, `#compile`, `run_cmd`, `run_elab`, `run_meta`, `builtin_initialize` and `set_option` (lines 108 and 109
of `scripts/plateau_north_edge_history/check_outputs.py`). In the code (comments and strings removed) it also
rejects `@[` and, ANYWHERE as a whole word, every declaration and command word of its lines 112 to 114
(`instance`, `attribute`, `notation`, `macro`, `syntax`, `elab`, `opaque`, `partial`, `initialize`, `export`,
`def`, `abbrev`, `structure`, `inductive`, `class`, `deriving`, `infix`, `prefix`, `postfix` and their variants —
so none of these words may be used even as a local name); and it expects each `theorem` at the start of a line,
after at most `private`, followed by a name without a dot (a private helper is named `[A-Za-z][A-Za-z0-9_']*`, a
public theorem by its target short name). Check that reading (the header of that file, its lines 8 to 34, and its
lines 108 to 120). The stripper of that scan does not recognise character literals: use none.

## Phase 1 — the modules (the only repository change: two new files in one new directory)
0. Preflight, read-only: `date -u`; HEAD; `branch --show-current`; the status (expected 1 line, the record);
   nothing staged (`diff --cached --name-only`, 0 lines); create `A`; `nice -n 19 lake env lean --version`. Log the
   clock.
1. Read the commission and `OPEN/*` in full; read `WT/AGENTS.md` in full; read the record and the paper audit
   (rule 8; above all its §§3 and 6 and its lines 124 to 137); read the modules that hold the declarations listed
   above, and whatever else you need (named files only; rule 7). Read the actual theorem statements; do not rely
   on the summaries in the audit, in the commission or in this brief where a repository declaration exists.
2. THE MODULE OF A, B, C. Create `{WT}/{D}/LastVisit.lean` and prove TB, TC and TA. Compile one process at a time.
   When it is final: `nice -n 19 lake build {NS}.LastVisit` with its output kept in `A/build_LastVisit.txt`; then
   the final module explicitly, `nice -n 19 lake env lean {WT}/{D}/LastVisit.lean`, output in
   `A/lean_LastVisit.txt`. Record its sha256 in your log before you begin the second module.
3. THE MODULE OF D. Create `{WT}/{D}/SupportArcs.lean` and prove TD. When it is final:
   `nice -n 19 lake build {NS}.SupportArcs`, output in `A/build_SupportArcs.txt`; then `nice -n 19 lake env lean`
   on the final file, output in `A/lean_SupportArcs.txt`. If you had to change the first module while working on
   this one, rebuild it as in step 2 under new output names and say so.
4. The repository build `nice -n 19 lake build`, output in `A/build_repository.txt` (if Lake rebuilds inherited
   modules, let it finish and say so). The commission: {q("Build each new module explicitly and run the repository build serially on the M2.")}
   Record every warning verbatim; the final modules compile without warnings.
5. Conformance, by your own run and SEPARATELY WRITTEN (the commission: {q("Write independent Lean examples importing the public theorems.")} {q("Check the exact four types.")} {q("Extract k once from A and apply B and C to that witness.")}
   {q("Under the shortest-gap hypotheses combine A with the accepted F2 (GapThreeCriterion.lean:225) to check, for the same c and k,")}
   {q("The visit is to z.")} {q("Also derive from D and admissibility, at arbitrary x, the contract example")} {q("Use arc constancy to pass from an arbitrary side to its entry representative.")}
   {q("Capture the examples, their results and the fully elaborated public signatures.")} I write a second set of my own, which you will not see before
   yours is frozen): `A/conform.lean` imports both new modules AND
   `TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion` and, in a namespace of its own, writes the
   contracts FROM THE COMMISSION'S NOTATION — a local `abbrev TopRight (F : List Cell) (c : Cell) : Prop` that is
   the displayed conjunction, local abbreviations for t, F, σₘ, Tₘ, hₘ, qS, qN and for Last(k) as the commission's
   section 1 writes them — and contains these `example`s, each closed by the published theorems applied to
   hypotheses, with anonymous-constructor plumbing, parity tables and index arithmetic only:
   (i) THE FOUR EXACT TYPES: the first four propositions of `OPEN/targets_fixed.lean`, generated from that file by
   script and not retyped, each as `example : <proposition> := @<name>`; and each of A, B, C, D again in the
   commission's notation (your abbreviations);
   (ii) ONE WITNESS: for F1's hypotheses and a prescribed c, obtain k from A ONCE and prove for that very k:
   Last(k) (its three clauses), `Exchanged σₖ c` by B, the label `natParity (k + 1)` at each of the four sides of
   c by C (as `∀ s` and at the four literals), and A's value at qN;
   (iii) THE SHORTEST-GAP CONTRACT (E1 of the targets file, generated by script, and again in your notation): under
   D's hypotheses and a prescribed top-right c, for the k that A supplies:
   `(∃ z : Cell, ∃ s : Side, Tᵤ.CurveConnected qS ⟨z,s⟩ ∧ 0 < visitCount σᵣ z) ↔ k % 2 = 0`, from A and the
   accepted F2 with a parity table; and the same equivalence for EVERY k with Last(k) (from C at `Side.south`, F1
   and F2), as a separate example;
   (iv) THE MASK CONTRACT (E2 of the targets file, generated by script): at an arbitrary cell x,
   `returnMask u v x ↔ ∃ s : Side, labelDifference u v ⟨x,s⟩ = 1`, from D and `labelDifference_admissible`, using
   the arc constancy of an admissible change to pass from an arbitrary side to its entry representative;
   (v) THE COUNTER READING: A's equation at qN is equivalent to
   `(W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).counters ⟨(c.1, c.2 + 1), Side.south⟩ % 2 = (k + 1) % 2`
   (by the definitions of `historyParity` and `natParity` at the variable indices);
   (vi) SCOPE: B and C in a context that also holds a ρ with `FirstSinglePass u v ρ` and a gap hypothesis, unused —
   once with `v = u + ρ + 2`, once with `v = u + ρ + 3`, once with `u + ρ + 3 < v`; B and C at `k + 1 = u` (the
   empty interval: the third clause of Last(k) then holds vacuously, proved inside the example); D with
   `BlankReturnDataEq (u + 2) (v + 2)` and with its negation as an additional, unused hypothesis; D at `ρ = 0`
   under its own hypotheses; D applied at a cell x for which `¬ returnMask u v x` is NOT assumed.
   Then, for each of the four theorems, `#check @<name>` twice, once plainly and once under
   `set_option pp.proofs true in` (the plain form prints the proof argument of `returnTime` as `⋯`), and
   `#print axioms <name>`. Run `nice -n 19 lake env lean {SP_}/lvs/conform.lean` with the output in
   `A/conform_out.txt`. Allowed dependencies: `propext`, `Classical.choice`, `Quot.sound` only.
6. Inventory by defining module, by your own run (the commission: {q("Inventory every new proof-module constant, including private and generated declarations, by exact kernel identity, kind and defining module.")}):
   `A/inventory.lean` imports both new modules and lists, sorted, every constant of the environment whose DEFINING
   MODULE is one of the two new modules (private and generated auxiliary constants included), each with its kind
   (theorem, definition, ...), its module and whether it is private — the technique of
   `scripts/plateau_north_edge_history/KernelAudit.lean`. Output `A/inventory_out.txt`. Report the total, the count
   per module, the public names (exactly four expected: three and one), the kinds, and EVERY constant whose name
   does not lie in the namespace or is generated: the later audit must know them.
7. Scans by script, output `A/scan.txt`: the modules contain none of the tokens of D3's last sentences; list every
   `decide`, `rfl`, `simp`, `omega` call whose goal mentions a numeral index or time of `lapIter`, `visitCount`,
   `returnTime`, `walkFootprint`, `tiling`, `historyParity`, `W` or a counter — there should be none (the numerals
   of the statements and routes are the offsets 1, 2 and 3 added to variable indices, the visit-count values 0, 1
   and 2, the increment 2, the coordinate offset 1 of the north neighbour, the modulus 2 and the parities 0 and 1,
   which are not concrete indices or times) — each with its line and what it proves.
8. State check, read-only: the status (expected 2 lines: the record and the new directory);
   `git -C {WT} --no-optional-locks diff --stat` (empty: no tracked file changed); nothing staged;
   `shasum -a 256 -c {SP_}/baseline_lvs/tracked.sha256` (run with `WT` as the working directory, as every command)
   with its output in a file under `A` and the count of lines ending `: OK` (expected 12,380) and of other lines
   (expected 0) in your log.

## Later phases (do NOT start them; each needs my go-ahead)
A focused driver for the new declarations under a new folder of `scripts/` (signatures and the contract examples;
an inventory by defining module with exact kernel identities and dependencies, compared with an independent
inventory from the compiled environment; the source scan; the archive guard), modelled on
`scripts/plateau_north_edge_history/`; the exporter and nanoda check of the full dependency closure from an
isolated final-source snapshot with the valid, ill-typed, forbidden-dependency and public-target proof-body
mutation controls (run by the session; you run no build while it runs); ONE run each of the eight inherited
drivers and of the new one, serially, each into a genuinely fresh destination, with the 49 inherited outputs
compared byte for byte against their baseline blobs; then the report (with the three superseded wordings) and the
evidence, each text read adversarially by the other party before anything is placed; ONE local commit of explicit
paths. Keep your logs so that each file's maker can be named.

## Hand-back 1 (through your final message; concise; findings as TEXT here, in no file)
First line `PHASE 1 COMPLETE: both modules compiled; nothing staged` or `STOPPED: ...`. Then, each on its own: each
module (lines, bytes, sha256, its import list); what compiled, with dated times and every warning; the repository
build's last line; conformance (the examples of step 5, all accepted or which not; the `#check` outputs verbatim);
the dependencies printed by `#print axioms` for each theorem; the inventory (total, per module, the four public
names, every private helper with its statement in one line, every generated constant, every constant outside the
namespace); for A, B and C, WHERE (module lines, helper names) each step of the commission's route is carried out —
the visited set at u and the witness k, the preservation of the symbol from k + 1 to u, the evenness at u from F1,
the single-pass and double-pass cases of the exchange, the label of each side at k + 1, its constancy up to u, the
empty interval, the transfer to qN — AT WHICH STAGE INDEX EACH SYMBOL, VISIT COUNT AND LABEL IS READ; for D, WHERE
each step is carried out (no carriage on the laps u to r; exactly one of the laps r + 1 and r + 2 for each entry
side; the visit counts as natural numbers on each lap of the interval and their sum; the symbol at v as the symbol
at u plus `increment 2`; the rotor contradiction), which private helpers of frozen modules you proved again and
whether you changed them, and WHETHER THE COMMISSION'S ARGUMENT FOR D AND THE AUDIT'S DEDUCTIONS FOR A, B AND C
HOLD AS STATED OR NEEDED A REPAIR (say exactly which step, if any, was wrong or incomplete on paper); whether a
theorem or helper of `LastVisit.lean` takes ρ, a gap hypothesis or `FirstSinglePass` (none should), and whether TD
or one of its helpers takes a hypothesis on x (none should); where a proof departs from the commission's route,
and why; every use listed by the scan of step 7; anything of a target not achieved exactly as fixed, with the
first missing implication as a Lean proposition and the strongest checked result; any design objection (D1 and D2
above all: two modules in a new directory, the theorem names, Last(k) as one conjunction hypothesis, the absence
of definitions, and whether you read the inherited drivers as I do); any note of this brief that is wrong;
anything in the commission that this brief gets wrong; every failure, rerun, breach and harness display with its
dated clock reading — count your messages with more than one tool call, your commands with a relative repository
path and your commands with a second `cd` before you write `none`; whether your context was compacted, with the
clock reading you logged; what you did NOT do.
'''
open(out, 'w', encoding='utf-8').write(T)
print('brief written: %d lines, %d words, %d bytes | commission quotations asserted: %d | longest line %d' % (T.count('\n'), len(T.split()), len(T.encode('utf-8')), NQ[0], max(len(l) for l in T.split('\n'))))
