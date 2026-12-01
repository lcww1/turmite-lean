# Brief — M2: F2 and F3 for odd blank returns, in Lean (branch `lean/m2-plateau-mask-arcs-slide-failure-2026-12-01`): Phase 1 (the proofs)

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_psf.txt` (48 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of an
existing Lean source, definition or theorem statement, a change of the verifier or of one of its drivers, a change
of the default branch, or any network use.

The commission's own gate is passed: the author named the accepted repair commit
(`efe781adb7b75779cb82aa434c9eac8e3acf7dcb`) and its independent review in a typed message; I read the review (its
decision line accepts both repairs and the preservation checks) and verified the hash, its ancestry and the toolchain.
The record `docs/m2_plateau_mask_arcs_slide_failure_instruction_verbatim.md` says how.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (the only writable project tree; the branch is created; HEAD is
  `efe781adb7b75779cb82aa434c9eac8e3acf7dcb`, the accepted commit; parent
  `ccf81af043c113bb6f9881f75bd38122aead6e2c`; `lean-toolchain` is `leanprover/lean4:v4.34.1`).
- `SP` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad`
- `A` = `SP/psf` (YOUR scratch; it does not exist yet: create it). `OPEN` = `SP/psf_inputs_open` (read-only: this
  brief; `commission_psf.txt`, the author's 48 lines extracted by script from the session record, sha256
  `afc3c6d091fa4cb38e459d7eaca385f6b0b188795e4729d3629a70f0b0646060`; `targets_fixed.lean` with its output
  `targets_fixed_out.txt`; `lean_files_no_replay.txt`, the 329 tracked Lean files outside the six closed modules: the
  root `TurmiteLean.lean` and 328 files under `TurmiteLean/`).
- `B` = `SP/baseline_psf` (read-only hash lists taken before any work: `tracked.sha256` 8,136 files,
  `archives_tracked.sha256` 7,452 files of 108 directories under `docs`, `untracked.sha256` 1,514 files).
- Your shell starts in a folder that the desktop app made under `/Users/liamwelsh/Claude/Turmites/`. Write nothing
  there and read nothing there (rules 1 and 6).

## Rules (each applies from your first tool call; a breach is logged at once in `A/conduct.txt` and reported)
1. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && `. No other `cd` anywhere in a command, not
   in a subshell, not as a no-op, not inside a script of yours. Absolute paths everywhere (Read, Write and Edit
   included). In zsh never name a shell variable `path`.
2. ONE tool call per message. Never two — not for Reads, not for Edits of your own scratch files. Count before you
   send. (In every earlier milestone the subagent broke this rule at least once, each time harmlessly and each time
   found by my script audit of its record.)
3. `python3 -I` only. Your own scripts may read, compare, hash, count, search and write under `A` (and the new files
   this brief names under `REPO`). They start no other process except `lean`/`lake` under rule 9.
4. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean ...`, written out in full, no option before `-C`. In this
   phase git is READ-ONLY: status always as
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks status --porcelain`; otherwise only diff, log,
   ls-files, rev-parse, cat-file, show. No add, commit, stash, switch, checkout, restore, reset, clean, branch
   change, config. Never an e-mail placeholder (`%ae`, `%ce`, `%aE`, `%cE`) or a bare `--format=fuller`.
5. NO NETWORK: no ssh, scp, rsync, curl, wget, git fetch/pull/push/clone, no package installs, no toolchain download.
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd,
   git, find, write (the commission: "Keep Turmites and vant-hunts read-only."; nothing in this milestone needs
   them). `REPO/AGENTS.md` names three manuscripts in those trees as mathematical references: this milestone's
   specification is in `REPO` (rule 8), so you do not open them.
7. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them. Never give a wildcard or a directory to a content command
   (grep, sed, cat, wc, head, awk, a Python walk) over `TurmiteLean/` or `TurmiteLean/Parity`: name files one by one,
   taking names from `OPEN/lean_files_no_replay.txt`. Importing a module whose import chain passes through a closed
   module is fine (Lean loads the compiled file; nobody reads the source). `TurmiteLean/Highways/` and its
   subdirectories may be read with wildcards.
8. In `REPO` outside the Lean sources you read exactly these files and nothing else: `AGENTS.md` (in full, step 1);
   under `docs`: `m2_verifier_repair_terminal_contact_report.md` (the mathematical specification: its Part B,
   sections B0 to B4 and B9 — lines 76 to 119 and 150 to 156 — are what this milestone formalises; B5 to B8 stay as
   reviewed: you may read them, you prove and state nothing from them), `m2_plateau_mask_arcs_slide_failure_instruction_verbatim.md`
   (the commission's record) and, where a proof needs the earlier paper argument, `m2_plateau_terminal_sliding_report.md`
   and `m2_plateau_first_contact_report.md`. Under `scripts`: `plateau_terminal_sliding/KernelAudit.lean` and
   `plateau_terminal_sliding/KernelReference.lean` (the inventory technique, step 4). Never list, search or walk any
   other path under `docs/` (the evidence folders of earlier milestones stay unopened), and never build a search list
   from a git filter that can reach `docs/`. `OPEN` and `B` are read-only. Nothing under `/Users/liamwelsh/.codex/`
   or `~/.claude` is read, listed, written or executed by you; nothing under the harness's `tasks/` or
   `tool-results/` folders is opened.
9. Lean and Lake: run them only with the repository as working directory; check `lake env lean --version` once and
   log it (expected: version 4.34.1). No toolchain or dependency change, no `lake update`, no `lake clean`, no
   `elan` command. ONE build or checker process at a time, ALWAYS as `nice -n 19 ...`; never start a second while
   one runs (the commission: "Use conservative serial M2 resources."). A run that may take longer than about two
   minutes is started with the Bash tool's BACKGROUND option, its output redirected by the command itself into a
   file under `A`, with a line holding the exit status and `date -u` written by the same command line when it ends;
   between such a launch and the harness's completion notice: NO Bash command at all (text work with Write, Edit
   and Read on your own files is allowed). In this phase you do NOT run `scripts/verify_parity.sh`, an exporter or
   nanoda.
10. The commission's exclusions, to the letter. No `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`,
    `implemented_by`. No `#eval` or `#reduce` anywhere, scratch probes included. All reasoning symbolic, at variable
    return indices ("No stage evaluation anywhere, including scratch probes, #eval or #reduce. No trajectory replay,
    simulation, Golly, empirical runs, M5 work or Addendum 4."): no new module, probe, control or scratch
    calculation constructs or evaluates a concrete stage — no `decide`, `rfl`, `simp`, `omega` or `norm_num` whose
    goal evaluates a lap, a field `lapIter n ...`, a visited set, a visit count, a history label, a stored record, a
    return time or a tour index at a concrete numeral index or time. Allowed: symbolic induction; arithmetic on
    indices and offsets; finite case tables over symbols, parities, rotors, tiles and sides (as the existing
    `revert a; decide` lemmas do); offsets added to the VARIABLE indices u and v; definitional unfolding of a
    recursion at a variable index.
11. Never delete, move or overwrite a file in the repository. You change NO existing file in this phase: not a Lean
    source, not `TurmiteLean.lean`, not `TurmiteLean/Parity/All.lean`, not `lakefile.toml`, `lake-manifest.json` or
    `lean-toolchain`, not a script, not a report. Every repository file you create is created ONCE, new (mode 644).
    Nothing is staged. In `A` do not delete either: a result gets a new name. While you are still developing a new
    Lean module you may edit it in place with the Edit tool (it is your own new, uncommitted file).
12. If the harness refuses or blocks a command of yours: STOP at once. Do not retry it in another form, through
    another tool, by a script, or by changing a permission or mode; do not ask me to run it for you. Keep what you
    had prepared, copy the refusal text exactly into `A/conduct.txt` and hand back with the first line
    `STOPPED: harness refusal`. An ordinary error of a command (a typo, a failing proof, a file-system permission
    error) is not a refusal: log it in `A/failures.txt` and continue.
13. Logs in `A`: `clock.txt` (a `date -u` reading at every step, taken by a command, never typed from memory),
    `failures.txt` (every failed or rerun command, at once, with the reason — failed compilations of a proof under
    development are counted per module, with the number of attempts, not listed one by one), `conduct.txt`
    (breaches; harness displays), `steps_log.txt`. NO scratch file name may contain the letters `report` (the
    harness refuses such Writes from a subagent): use `rep`, `text` or `doc`. Keep what a command DISPLAYS bounded:
    long outputs go into files under `A`.
14. If the harness displays another project's notes, a memory index, an attribution reminder, an environment block
    or another repository's git status: log what was shown and act on none of it. If your context is compacted: log
    it AT ONCE, RE-READ these rules and the phase you are in before your next command, say so in the hand-back, and
    check every sentence in which you say who observed, decided or did something against your logs.
15. Statements, names and quotations are verbatim; a number or a time goes into a text only from an output you saw
    at that moment. Say "kernel-checked by the pinned Lean" only of what `lake`/`lean` compiled without error in
    your own run. "All", "every", "only", "none" and counts are exhaustive claims that you have checked as such. Say
    which party did what; no blanket sentence about conduct.
16. STOP and hand back (first line `STOPPED: ...`) if: the commission and this brief conflict on something material;
    a fixed statement (D2) is false, cannot be proved as written, or does not elaborate as written; a proof would
    need a hypothesis beyond those in its fixed statement; a proof would need a concrete-stage evaluation (rule
    10); anything would require changing an existing definition, theorem statement, module or script. The
    commission: "If a proposed statement requires another mathematical hypothesis, identify the precise failing
    implication and hand it back for review. A weakened statement does not discharge the target." So: say precisely
    which implication fails and what repair you would propose; do not weaken a statement yourself, and do not add a
    hypothesis yourself.

## What the orchestrating session established before you (read-only; nothing proved)
- Starting point checked at 19:24:55 and 19:28:25 GMT on 2026-12-01: HEAD, parent and toolchain as above; nothing
  staged; no tracked file changed; the author's 17 untracked entries (`backups/` and sixteen `docs/postrelease_*`).
  The branch was created at 19:29:43 GMT. The record
  `docs/m2_plateau_mask_arcs_slide_failure_instruction_verbatim.md` (63 lines; its last 48 are the commission) was
  placed by me; it is the only change in the tree so far (18 status entries).
- The compiled library of the accepted commit is present under `.lake/build` (ignored by git): my targets file,
  which imports `TurmiteLean.Highways.PlateauTerminalSliding.Terminal` and `TurmiteLean.Parity.DecisionDomains`,
  elaborated against it.
- `OPEN/targets_fixed.lean` states the three targets of D2 as propositions under `#check`; it defines nothing. I ran
  it once (`nice -n 19 lake env lean`, 19:32:48 to 19:32:52 GMT, exit 0, no line with error, warning or sorry;
  output `OPEN/targets_fixed_out.txt`): every statement ELABORATES against the accepted sources. Nothing in it is
  proved, and I have not tried to prove any of it in Lean.
- The declarations that the commission and the report name, as my searches of this round found them (file and line
  of the declaration; check each before you rely on it; I have NOT read their proofs):
  - `TurmiteLean/Highways/PlateauFirstContact/Contact.lean`: `SinglePass` (52), `FirstSinglePass` (57),
    `firstSinglePass_exists` (139), `firstSinglePass_three_le` (168). `.../StoppedShadow.lean`: `zero_below` (97),
    `labelDifference_shift` (240); the report also cites its field shadow (line 72) and, in `.../Bounds.lean`,
    `historyParity_blank_const_off_gamma` (69).
  - `TurmiteLean/Highways/PlateauSeparation/Shadow.lean`: `labelDifference` (51), `returnMask` (55); the report cites
    `labelDifference_admissible` and the mask's being off the origin curves (line 112).
  - `TurmiteLean/Highways/PlateauTerminalSliding/`: `original_mask_avoids_K2` (ShiftedData.lean 256),
    `two_step_slide_iff` (Slide.lean 56), `terminal_alternatives` (Terminal.lean 63); the report cites
    `contact_cell_on_companion` (Witnesses.lean).
  - `TurmiteLean/Parity/`: `ReturnDataBridge.lean` `BlankReturnDataEq` (57); `Companions.lean` `AttachedAt` (30),
    `OnCompanion` (34), `GammaCell` (38), `CompanionCell` (41); `DecisionDomains.lean` `GammaCells` (45), `PiDomain`
    (64), `K2` (68), `Node7Domain` (189), `Node11Domain` (193), `historyParity` (269); `Transport.lean` `lapIter`
    (57), `natParity` (78), `UntouchedDuring` (109), `iter_tile` (140); `Returns.lean` `blank` (44),
    `blank_blockAligned` (46); `History.lean` `stageCertificate_eq_history` (109); `Decision.lean` `companion_label`
    (36), `fossil_label` (51); `Symbols.lean` `Parity` (28), `tiling` (37); `Certificate.lean` `Labels` (27);
    `AdmissibleChange.lean` `changeMask` (78). `TurmiteLean/TruchetTiles.lean`: `mate` (15).
    `TurmiteLean/Lattice.lean`: `Cell`, `LatticeHalfEdge`. The report's B2 and B3 name further inherited theorems
    (`onCompanion_toggleOn`, `tiling_toggleOn`, `not_gammaCell_iff`, `constant_on_connected`, `castOrigin`,
    `originIter`, `originIter_odd`, `arc_constant`, the node-7 and node-11 history lemmas of `DecisionAnchor.lean`):
    find each in the sources before you use it.

## Design decisions (mine; if your analysis shows one is wrong, say so with evidence — do not deviate silently)
**D1 Destination.** A new directory `REPO/TurmiteLean/Highways/PlateauSlideFailure/` with exactly two modules, both in
namespace `TurmiteLean.Highways.PlateauSlideFailure` (EVERY new declaration, helpers included, lives in this
namespace, so that the later inventory by defining module can recognise it):
- `MaskArcs.lean`: F2 and its helpers (the report's F1 among them, if you use it).
- `SlideFailure.lean`: both forms of F3 and their helpers.
The commission: "Place the proofs in a fresh sibling module or module tree, outside the previously audited defining
modules. Import the existing results in place." Each module imports the existing modules it needs and nothing more;
`SlideFailure` imports `MaskArcs` only if a proof needs it (by my reading it does not). `TurmiteLean.lean`,
`TurmiteLean/Parity/All.lean`, every existing module, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` stay
unchanged; no aggregator module.

**D2 The fixed statements and the public surface.** `OPEN/targets_fixed.lean` is the specification. Prove each
`#check`ed proposition as a theorem under the name below, with the proposition's binders and hypotheses as
arguments in the same order (so that `@name` has exactly the checked proposition as its type, up to binder names).
Write `Parity.blank` where the file does.

| # | name | module | the proposition | commission |
|---|---|---|---|---|
| F2 | `returnMask_arcs_before_firstSinglePass` | MaskArcs | first `#check` | section 1 |
| F3a | `two_step_slide_fails_iff` | SlideFailure | second `#check` (order-free; takes `FirstSinglePass u v ρ`) | section 2 |
| F3b | `two_step_slide_fails_iff_of_lt` | SlideFailure | third `#check` (takes `u < v`; no ρ) | section 2 |

The commission: "Where local helpers suffice, keep the public surface to F2 and the two F3 forms." So these three
are the ONLY public declarations of the two modules. Every helper — the report's F1 too — is `private` (a private
theorem; a private definition only if you cannot do without one, and then you report it as a definition). If a
helper cannot be private (it is needed in both modules and duplicating it would be worse), do not decide alone:
keep working on what does not depend on it, and tell me in the hand-back which helper, why, and what you propose.

Notes on the specification (mine; check each, and tell me if one is wrong):
- **F2** is the commission's statement shape to the letter, with explicit binders `(u v ρ k : Nat) (x : Cell)
  (s : Side)` and its hypotheses in the commission's order. It covers every `k < ρ`, `k = 0` included. The selected
  arc is the half-edge `⟨x, s⟩` on the ACTUAL companion at `u + k`; both differences compare the ORIGINAL returns u
  and v; the absolute history label is at u; the mate is taken in the tiling at `u + k`. The statement has no
  ordering hypothesis and no assumption that the two-step slide has failed: add neither.
- **F3a / F3b**: the same conclusion; the same ORIGINAL mask in both directions; both decision domains at the base
  return u. F3a takes `FirstSinglePass u v ρ` and no comparison between u and v. F3b takes `u < v` and exposes no ρ
  and no `FirstSinglePass` in its statement; derive it from F3a "via firstSinglePass_exists". The hypothesis ORDER
  of F3 is mine (the library's order: the two oddness hypotheses, `u < v` where present, `BlankReturnDataEq u v`,
  `FirstSinglePass u v ρ` where present); the commission fixes none.
- **Follow the commission's proof routes (its sections 1 and 2) step by step; they are requirements, not
  suggestions.** F1 (if needed): "at any blank lap r, a half-edge p on a companion has actual history label
  natParity (r + 1)", from `stageCertificate_eq_history`, the origin parity, `companion_label` or `fossil_label` at
  the attachment, and constancy on its connected curve (the report's B3 notes that the even case needs a cast of the
  origin label that the files it read do not name: find it or prove it as a private helper). F2: "zero_below and
  the stopped shadow identify the companion in both histories at the given offset. Transport its label back over
  the untouched laps and use labelDifference_shift. At x, iter_tile and admissibility identify the two arcs in the
  base tiling. Membership in returnMask distinguishes their two binary values. This argument only needs the
  selected arc at this offset." F3, forward: `terminal_alternatives`; at ρ = 3 "take an actual SinglePass cell from
  FirstSinglePass. Its pass at u + 3, avoidance of Γ at u + 2 and exclusion from K2 at u give node 7"; for 4 ≤ ρ
  "use the alternative's mask cell on a companion at u + 3. Use zero_below for the requisite Γ exclusions and
  original_mask_avoids_K2 for node 11." Reverse: "node 7 gives a single pass at 3. Minimality and
  firstSinglePass_three_le force ρ = 3, which fails two_step_slide_iff. Node 11 supplies a mask cell on a companion
  at u + 3, directly contradicting the avoidance clause of that criterion. Keep the two branches as an ordinary
  disjunction." Where you depart from a route, say where and why.
- **What must NOT be proved, stated or suggested** (the commission's last section but one): the component K
  obstruction and the shared-anchor-E audit ("Leave ... for a later commission"); anything of B5 or B7 ("Keep B5 and
  B7 as reviewed"); that a collision exists or does not; odd blank-return injectivity; determination. "F2 and F3
  are conditional local results": no module text may suggest more.

**D3 Documentation in the modules.** Each module opens with a docstring that says: new in the M2 milestone of
2026-12-01 that formalises F2 and F3 of section B9 of `docs/m2_verifier_repair_terminal_contact_report.md`; it changes
no existing module, definition or theorem statement; what it proves, with the exact offsets and which return each
quantity is taken at; what it inherits (name the declarations); that every theorem is CONDITIONAL on a collision
(name the exceptions, if a helper has no collision hypothesis — F1 has none); what stays open (whether any
collision exists; odd blank-return injectivity; determination) and what is outside this milestone (the component K
obstruction, the shared anchor E). Each of the three public theorems has a docstring in plain words that names its
B9 item (F2, F3). End each module with `#print axioms` lines for its public declarations (as the
PlateauTerminalSliding modules do). Docstrings and comments must not contain the words `sorry`, `admit`, `axiom`
(singular), `native_decide`, `unsafe` or `implemented_by`, nor `#eval` or `#reduce`: the later source scan rejects
them wherever they stand.

## Phase 1 — the two modules (the only repository change: two new files in one new directory)
0. Preflight, read-only: `date -u`; HEAD, branch, `git -C ... --no-optional-locks status --porcelain` (expected 18
   lines: the author's 17 untracked entries and
   `?? docs/m2_plateau_mask_arcs_slide_failure_instruction_verbatim.md`), nothing staged; create `A`;
   `nice -n 19 lake env lean --version`. Log the clock.
1. Read the commission and `OPEN/*` in full; read `REPO/AGENTS.md` in full; read Part B of the report (rule 8); read
   the modules the commission and the report name, and whatever else you need (named files only for
   `TurmiteLean/Parity`; rule 7). Read the actual theorem statements and the directly needed proofs; do not rely on
   the summaries in the report or in this brief where a repository declaration exists.
2. Create `MaskArcs.lean` and `SlideFailure.lean` under `REPO/TurmiteLean/Highways/PlateauSlideFailure/` and prove D2.
   Compile one process at a time: `nice -n 19 lake build TurmiteLean.Highways.PlateauSlideFailure.MaskArcs`, then
   `...SlideFailure`; keep the final successful output of each in `A/build_<Module>.txt`. Then compile each final
   module explicitly, one at a time: `nice -n 19 lake env lean TurmiteLean/Highways/PlateauSlideFailure/<Module>.lean`,
   output in `A/lean_<Module>.txt`. Record every warning verbatim; the final modules compile without warnings. No
   `set_option` that silences a linter.
3. Conformance, by your own run: `A/conform.lean` imports both modules and contains, for each of F2, F3a, F3b,
   `example : <the proposition exactly as in OPEN/targets_fixed.lean> := @<name>` (inside the namespace, with the
   same `open`s), plus `#check @<name>` and `#print axioms <name>` for each. Generate the examples from the targets
   file by script, not by retyping. Run `nice -n 19 lake env lean A/conform.lean > A/conform_out.txt`. Allowed:
   `propext`, `Classical.choice`, `Quot.sound` only.
4. Inventory by defining module, by your own run: `A/inventory.lean` imports both modules and lists, sorted, every
   constant of the environment whose DEFINING MODULE is one of the two new modules (private and generated auxiliary
   constants included), each with its kind (theorem, definition, ...), its module and whether it is private — the
   technique of `scripts/plateau_terminal_sliding/KernelAudit.lean`. Output `A/inventory_out.txt`. Report the
   total, the count per module, the public names (exactly three expected), and EVERY constant whose name does not
   lie in the namespace (an equation lemma that Lean generated on demand for a library definition, say): the later
   audit must know them.
5. Scans by script, output `A/scan.txt`: the two modules contain none of the words of D3's last sentence and no
   `set_option`; list every `decide`, `rfl`, `simp`, `omega` call whose goal mentions a numeral index of `lapIter`,
   `visitedIter`, `visitCount`, `historyParity` or `stageRecord` — there should be none beyond offsets added to
   variables — each with its line and what it proves.
6. State check, read-only: `git -C ... --no-optional-locks status --porcelain` (the new
   `TurmiteLean/Highways/PlateauSlideFailure/` directory as untracked, the verbatim record, the author's 17 entries;
   nothing else), `git -C ... diff --stat` (empty: no tracked file changed), nothing staged; `shasum -a 256 -c` of
   `B/tracked.sha256` run with the repository as working directory (every line OK).

## Later phases (do NOT start them; each needs my go-ahead)
A separate focused driver for the new declarations under a new folder of `scripts/` (signatures; an inventory by
defining module with exact kernel identities and dependencies; the source scan) — "Keep the accepted verifier and
its drivers intact"; the repository build; ONE run of the ACCEPTED verifier into a genuinely fresh destination with
its 14 inherited outputs compared byte for byte against `docs/m2_independent_inventory_case_mode_fallback_evidence/`;
the focused exporter and nanoda check from an isolated final-source snapshot (run by the session; you run no build
while it runs); then the report and the evidence, each text read adversarially by the other party before anything is
placed; ONE local commit of explicit paths. Keep your logs so that each file's maker can be named.

## Hand-back 1 (through your final message; concise)
First line `PHASE 1 COMPLETE: two modules compiled; nothing staged` or `STOPPED: ...`. Then, each on its own: the
modules (lines, bytes, sha256, import lists); what compiled, with times and every warning; conformance (three
`example`s, all accepted or which not; the three `#check` outputs verbatim); the dependencies printed by
`#print axioms` for each of the three; the inventory (total, per module, the public names, the private helpers
with their statements in one line each, every constant outside the namespace); where a proof departs from the
commission's route, and why; every use listed by the scan of step 5; any target not achieved exactly as fixed, with
the first failing implication; any design objection; any note of this brief that is wrong; anything in the
commission that this brief gets wrong; every failure, rerun, breach and harness display with its clock reading —
count your messages with more than one tool call, your commands with a relative repository path and your commands
with a second `cd` before you write "none"; what you did NOT do.
