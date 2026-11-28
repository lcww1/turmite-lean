# Brief — M2 shifted records and finite terminal sliding in Lean (branch `lean/m2-plateau-terminal-sliding-2026-11-27`): Phase 1

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_pts.txt` (71 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of an
existing Lean source, definition or theorem statement, a change of the default branch, or any network use.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (the only writable project tree; the branch is created; HEAD is
  `c2d8f0d7cb95b2e4f13a6a9f6d840421939e3492`, the commission's baseline; parent
  `6abe849ab7f31281c243b54ba07cc4b7cec383d1`; `lean-toolchain` is `leanprover/lean4:v4.34.1`).
- `SP` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad`
- `A` = `SP/pts` (YOUR scratch; empty now). `OPEN` = `SP/pts_inputs_open` (read-only: this brief; the commission, the
  71 lines that the author pasted, extracted by script from the session record, sha256
  `a9981857a6a6728e593a71f99b2a5242aa72fcc49b44c5c6f54f0a89de524a09`; `targets_fixed.lean` with its output
  `targets_fixed_out.txt`; `lean_files_no_replay.txt`, the 324 tracked Lean files under `TurmiteLean/` outside the
  closed modules — the root file `TurmiteLean.lean` is not in the list and is not needed).
- `B` = `SP/baseline_pts` (read-only hash lists taken before any work: `tracked.sha256` 6,637 files,
  `archives_tracked.sha256` 5,971 files of 103 directories under `docs`, `untracked.sha256` 1,514 files).
- Your shell starts in a folder that the desktop app made under `/Users/liamwelsh/Claude/Turmites/`. Write nothing
  there and read nothing there (rules 1 and 6).

## Rules (each applies from your first tool call; a breach is logged at once in `A/conduct.txt` and reported)
1. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && `. No other `cd` anywhere in a command, not
   in a subshell and not inside a script of yours. Absolute paths everywhere (Read, Write and Edit included).
2. ONE tool call per message. Never two. (In the previous milestone the subagent broke this rule twice, each time
   with calls that were individually harmless; both were found by my script audit of its record. Count before you
   send.)
3. `python3 -I` only. Your own scripts may read, compare, hash, count, search and write under `A` (and the new files
   this brief names under `REPO`). They start no other process except `lean`/`lake` under rule 9.
4. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean …`, written out in full, no option before `-C`. In this
   phase git is READ-ONLY: status always as
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks status --porcelain`; otherwise only diff, log,
   ls-files, rev-parse, cat-file, show. No add, commit, stash, switch, checkout, restore, reset, clean, branch
   change, config. Never put an e-mail placeholder (`%ae`, `%ce`, `%aE`, `%cE`) or a bare
   `--format=fuller`/`--pretty=fuller` in a git command.
5. NO NETWORK: no ssh, scp, rsync, curl, wget, git fetch/pull/push/clone, no package installs. No remote machine is
   contacted; no source is fetched.
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd,
   git, find, write (the commission: "Leave the Turmites and vant-hunts reference trees untouched."; nothing in this
   milestone needs them). `REPO/AGENTS.md` names three manuscripts in those trees as mathematical references: this
   milestone's specification is in `REPO` (rule 8), so you do not open them.
7. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them. Never give a wildcard or a directory to a content command
   (grep, sed, cat, wc, head, awk, a Python walk) over `TurmiteLean/`, `TurmiteLean/Parity`, `Phase2` or `Phase3`:
   name files one by one, taking names from `OPEN/lean_files_no_replay.txt`. Importing a module whose import chain
   passes through a closed module is fine (Lean loads the compiled file; nobody reads the source).
   `TurmiteLean/Highways/` and its subdirectories may be read with wildcards.
8. In `REPO` outside the Lean sources you read exactly these files and nothing else: `AGENTS.md` (the commission:
   "Read AGENTS.md" — read it in full in step 1); under `docs`: `m2_plateau_first_contact_report.md` (the
   mathematical specification: its §5 from "The shifted pairs" through "Terminal normal form", lines 69–73, and what
   you need of §§1–4), `m2_plateau_terminal_sliding_instruction_verbatim.md` (the commission's record) and, if you
   need it, `m2_plateau_first_single_pass_report.md` (the previous milestone's report). Never list, search or walk
   any other path under `docs/` (the evidence folders of earlier milestones stay unopened), and never build a search
   list from a git filter that can reach `docs/`. `OPEN` and `B` are read-only. Nothing under
   `/Users/liamwelsh/.codex/` or `~/.claude` is read, listed, written or executed by you; no transcript, no task
   file.
9. Lean and Lake: run them only with the repository as working directory; check `lake env lean --version` once and
   log it (expected: version 4.34.1). No toolchain or dependency change, no `lake update`, no `lake clean`, no
   `elan` command. ONE build or checker process at a time, ALWAYS as `nice -n 19 …`; never start a second while one
   runs (the commission: "Use conservative serial M2 resources."). Use the Bash tool's timeout (up to 600000 ms); if
   a build needs longer, run it in the background and wait for its completion notice — no polling loops, no parallel
   work that compiles. In this phase you do NOT run `scripts/verify_parity.sh`, an exporter or nanoda.
10. The commission's exclusions, to the letter. No `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`,
    `implemented_by`. No `#eval` or `#reduce` anywhere. All reasoning symbolic, at variable return indices ("No new
    concrete-stage evaluation, including scratch probes, simulation, Golly, replay experiments or empirical runs."):
    no new module, probe, control or scratch calculation constructs or evaluates a concrete stage — no `decide`,
    `rfl`, `simp`, `omega` or `norm_num` whose goal evaluates a lap, a field `lapIter n …`, a visited set
    `visitedIter n …`, a visit count, a history label, a stored record, a return time or a tour index at a concrete
    numeral index or time. Allowed: symbolic induction; arithmetic on indices and offsets; finite case tables over
    symbols, parities and rotors (as the existing `revert a; decide` lemmas do); the three cases of
    `visitCount_cases`; offsets added to the VARIABLE indices i and j; definitional unfolding of a recursion at a
    variable index. Nothing of Addendum 4, of M5 or of a remote machine.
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
    (breaches; harness displays). Log a rerun WHEN it happens, not later. NO scratch file name may contain the
    letters `report` (the harness refuses such Writes from a subagent); this holds however the file is made
    (redirection and scripts included): use `rep`, `text` or `doc` in names.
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
    need a hypothesis beyond `i % 2 = 1`, `j % 2 = 1`, `i < j`, `BlankReturnDataEq i j` and, for the individual
    lemmas, `FirstSinglePass i j τ` (the commission: "Individual lemmas may take FirstSinglePass i j τ as a premise.
    The final reduction must derive its witnesses from the original collision hypotheses alone."); a proof would
    need persistence at τ + 1, persistence of unrelated components, admissibility of δ at a shifted stage "from mask
    equality alone" (the commission's section 6 forbids assuming these), or a concrete-stage evaluation (rule 10);
    anything would require changing an existing definition, theorem statement or module. Say precisely what the
    first missing implication is and what repair you would propose; do not weaken a statement yourself (the
    commission: "Identify any missing implication or weaker result explicitly."). Component persistence below τ is
    NOT a stop: see the note on section 6 below.

## What the orchestrating session established before you (read-only; nothing proved)
- Baseline checked at 22:47:33 GMT on 2026-11-27: HEAD, parent and toolchain as above; nothing staged; no tracked
  file changed; the author's 17 untracked entries (`backups/` and sixteen `docs/postrelease_*`). The branch was
  created at 22:48:36 GMT. The record `docs/m2_plateau_terminal_sliding_instruction_verbatim.md` (78 lines, 12,808
  bytes; its last 71 lines are the commission) was placed by me; it is the only change in the tree so far.
- The compiled library of the baseline is present under `.lake/build` (ignored by git): my targets file, which
  imports `TurmiteLean.Highways.PlateauFirstContact.Bounds`, elaborated against it.
- The declarations the argument uses, as they stand in the sources at the baseline (line numbers from my displays of
  this round; check each before you rely on it):
  - `TurmiteLean/Highways/PlateauFirstContact/Contact.lean` (namespace
    `TurmiteLean.Highways.PlateauFirstContact`): `SinglePass` (52), `FirstSinglePass` (57),
    `firstSinglePass_exists` (139), `firstSinglePass_unique` (148), `firstSinglePass_lt` (159),
    `firstSinglePass_three_le` (168). `…/StoppedShadow.lean`: `field_shadow_upto` (70), `zero_below` (97),
    `visitCount_shadow_upto` (113), `visited_shadow_upto` (123), `mask_not_double_at` (139), `rotor_break` (174),
    `label_shadow_upto` (203), `labelDifference_shift` (240). `…/Bounds.lean`: the contact bounds (not displayed by
    me in this round).
  - `TurmiteLean/Highways/PlateauSeparation/Shadow.lean` (namespace `TurmiteLean.Highways.PlateauSeparation`; it
    writes `Parity.blank`, as the Highways modules do): `labelDifference` (51), `returnMask` (55),
    `labelDifference_admissible` (59), `field_eq_toggle` (66), `returnMask_visitCount_zero` (73),
    `returnMask_visitCount_one_zero` (78), `returnMask_not_companion` (85), `returnMask_visitCount_two_zero` (93),
    `returnMask_off_origin_curves` (109).
  - `TurmiteLean/Parity/ReturnDataBridge.lean`: `BlankReturnDataEq` (57; three conjuncts: visited sets, rotor
    fields in the orientation `rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)`, the complete records),
    `blankReturnDataEq_iff` (64). `TurmiteLean/Parity/StageRecord.lean`: `stageRecord` (35; F0 is `Exchanged σ`, F1
    is `Exchanged (lapSymbols σ)`, π is `fun x => parity (σ x.val)` on the record's own Π domain),
    `StoredArcState.mk_congr` (51), `stageRecord_piDom` (97). `TurmiteLean/Parity/StoredArcs.lean`:
    `StoredArcState` (248), `erase` (265).
  - `TurmiteLean/Parity/ChangeClassification.lean`: `tiling_eq_of_rotor` (74), `exchanged_eq_of_record` (120),
    `exchanged_lap_eq_of_record` (125), `StoredArcState.π_congr` (135), `stageRecord_piDom_of` (144),
    `parity_eq_on_piDom` (163; note that its record hypothesis has ONE visited set, `stageRecord σ V = stageRecord
    σ' V`). `TurmiteLean/Parity/ComponentToggle.lean`: `rotorOf_toggleOn` (91), `parity_toggleOn` (98),
    `gammaCell_toggleOn` (221), `visitCount_toggleOn` (229), `lapSymbols_toggleOn` (240), `exchanged_toggleOn`
    (253), `companionCell_toggleOn` (272), `companionCell_lap_toggleOn` (306), `stageRecord_toggleOn` (316; three
    premises: zero counts on T for σ and for `lapSymbols σ`, and no cell of a companion attached by the lap of
    `lapSymbols σ` in T).
  - `TurmiteLean/Parity/Companions.lean`: `AttachedAt` (30), `OnCompanion` (34), `GammaCell` (38), `CompanionCell`
    (41), `gammaCell_iff` (43), `not_gammaCell_iff` (46), `gammaCell_lap_confined` (117).
    `TurmiteLean/Parity/DecisionDomains.lean`: `GammaCells` (45), `AttachedCells` (61), `PiDomain` (64), `K2` (68),
    `K2_iff` (71). `TurmiteLean/Parity/Lap.lean`: `visitCount_cases` (79), `Exchanged` (92), `exchanged_iff` (153),
    `exchanged_single_iff` (167).
- `OPEN/targets_fixed.lean` states every target of D2 as a proposition under `#check`; it defines nothing. I ran it
  once (`nice -n 19 lake env lean`, 22:54:57–22:55:01 GMT, exit 0, no line with error, warning or sorry, output
  `OPEN/targets_fixed_out.txt`, 28 propositions): every statement ELABORATES against the baseline. Nothing in it is
  proved, and I have not tried to prove any of it in Lean.

## Design decisions (mine; if your analysis shows one is wrong, say so with evidence — do not deviate silently)
**D1 Destination.** A new directory `REPO/TurmiteLean/Highways/PlateauTerminalSliding/` with exactly four modules, all
in namespace `TurmiteLean.Highways.PlateauTerminalSliding` (EVERY new declaration, helpers included, lives in this
namespace, so that the later audit by defining module can recognise it):
- `ShiftedData.lean`: P1–P7. Imports `TurmiteLean.Highways.PlateauFirstContact.StoppedShadow` and the Parity modules
  it needs (`ChangeClassification`, `DecisionDomains`).
- `Witnesses.lean`: W1–W12. Imports `ShiftedData`.
- `Slide.lean`: S1–S6. Imports `Witnesses`.
- `Terminal.lean`: T1–T3. Imports `Slide`.
By my reading no fixed statement needs plateau geometry or a contact bound, so `…PlateauFirstContact.Bounds` is not
in these lists; import it (or another existing module) only if a proof needs it, and say which and why.
`TurmiteLean.lean`, `TurmiteLean/Parity/All.lean`, every existing module, `lakefile.toml`, `lake-manifest.json` and
`lean-toolchain` stay unchanged; no aggregator module (the later audit will build the root
`TurmiteLean.Highways.PlateauTerminalSliding.Terminal`).

**D2 The fixed statements.** `OPEN/targets_fixed.lean` is the specification. Prove every `#check`ed proposition as a
theorem under the name below, with the proposition's hypotheses as arguments in the same order (so that `@name` has
exactly the checked proposition as its type, up to binder names). Write `Parity.blank` where the file does. In the
order of the file (σ_r = `lapIter r Parity.blank`, V_r = `visitedIter r Parity.blank emptyVisited`, R_r =
`stageRecord σ_r V_r`, M = `returnMask i j`; O = the two oddness hypotheses, D = `BlankReturnDataEq i j`, W =
`FirstSinglePass i j τ`, L = `i < j`):

| # | name | module | hypotheses | commission |
|---|---|---|---|---|
| P1 | `shifted_data_iff_record` | ShiftedData | O, D, W; k ≤ τ | §2 "On this range the visited sets and rotor fields already agree": data equality ⇔ record equality |
| P2 | `shifted_record_iff` | ShiftedData | O, D, W; k + 2 ≤ τ | §2 "the same criterion classifies R_(i+k) = R_(j+k)" |
| P3 | `shifted_data_iff` | ShiftedData | O, D, W; k + 2 ≤ τ | §2 THE criterion, both directions |
| P4 | `mask_avoids_K2_iff` | ShiftedData | O, D, W; k + 2 ≤ τ | §2 the two avoidance conditions are equivalent |
| P5 | `shifted_data_iff_K2` | ShiftedData | O, D, W; k + 2 ≤ τ | §2 "the equivalent formulation that M avoids K2 Parity.blank (i+k)" |
| P6 | `mask_companion_in_piDom` | ShiftedData | O, D, W; k + 2 ≤ τ | §2 necessity: "hence lies in the stored parity domain" |
| P7 | `original_mask_avoids_K2` | ShiftedData | O, D | §3 "At the original pair M avoids K2 Parity.blank i." |
| W1 | `contact_cell_on_companion` | Witnesses | O, D, W; S_τ(x) | §3 k = τ−2: x on a companion of lap i + τ − 1, off the two record origin curves |
| W2 | `pi_witness` | Witnesses | O, D, W; S_τ(x) | §3 k = τ−2: membership in each record's π domain, and the two π values differ |
| W3 | `avoidance_fails_at_tau_minus_two` | Witnesses | O, D, W | §3 "At τ−2 the criterion in §2 still holds and its avoidance condition fails." |
| W4 | `exchange_decisions_opposite` | Witnesses | O, D, W; S_τ(x) | §3 "gives opposite decisions" for the laps at i + τ and j + τ |
| W5 | `F1_witness` | Witnesses | O, D, W; S_τ(x) | §3 k = τ−1: the stored F1 decisions at x differ |
| W6 | `F0_witness` | Witnesses | O, D, W; S_τ(x) | §3 k = τ: the stored F0 decisions at x differ |
| W7 | `shifted_data_ne_at_tau_minus_two` | Witnesses | O, D, W | §3 inequality of the data at τ − 2 |
| W8 | `shifted_data_ne_at_tau_minus_one` | Witnesses | O, D, W | §3 at τ − 1 |
| W9 | `shifted_data_ne_at_tau` | Witnesses | O, D, W | §3 at τ |
| W10 | `shifted_data_ne_at_tau_plus_one` | Witnesses | O, D, W | §3 at τ + 1, by `rotor_break` |
| W11 | `four_differences` | Witnesses | O, D, W; τ − 2 ≤ k ≤ τ + 1 | §3 "deduce ¬ BlankReturnDataEq (i+k) (j+k) for every τ−2 ≤ k ≤ τ+1" |
| W12 | `three_record_differences` | Witnesses | O, D, W; τ − 2 ≤ k ≤ τ | the RECORDS differ at the three offsets where a stored field differs |
| S1 | `two_step_slide_iff` | Slide | O, D, W | §4 THE exact two-step slide |
| S2 | `slide_requires_five` | Slide | O, D, W | §4 "a successful slide in fact requires τ ≥ 5" |
| S3 | `returnMask_shift` | Slide | O, D, W; k ≤ τ + 1 | §4 "their return mask is M" (every k ≤ τ + 1) |
| S4 | `firstSinglePass_shift` | Slide | O, D, W; k ≤ τ | §4 reindexing of the contact and its minimality (every k ≤ τ) |
| S5 | `firstSinglePass_shift_two` | Slide | O, D, W | §4 "FirstSinglePass (i+2) (j+2) (τ−2) holds" |
| S6 | `slide_package` | Slide | O, L, D, W; the slide succeeds | §4 "For a successful slide prove that …": every clause at once, with 5 ≤ τ |
| T1 | `terminal_alternatives` | Terminal | O, D, W; the slide fails | §5 the two terminal alternatives for one pair |
| T2 | `terminal_chain_of_first` | Terminal | O, L, D, W | §5 the chain, for the given least offset |
| T3 | `terminal_sliding` | Terminal | O, L, D | §5 "a single existence theorem for the full chain", witnesses from the collision hypotheses alone |

Notes on the specification (mine; check each one, and tell me if one is wrong — in the previous milestone one note
of my brief was wrong and went into a placed file):
- **No definition is fixed.** The targets file defines nothing; every statement is written out with the existing
  `SinglePass`, `FirstSinglePass`, `returnMask`, `labelDifference`, `stageRecord`, `K2`, `CompanionCell`,
  `GammaCell` and `Exchanged`. You may introduce helper definitions (a chain predicate, say) and helper lemmas,
  private or public; every fixed statement stays written out as in the targets file; report every helper with its
  statement, and every new definition as a definition.
- **Where the fixed statements differ from the commission's wording** (I will report these to the author as mine):
  (a) the order hypothesis `i < j` appears only in S6, T2 and T3, whose conclusions state `i + 2 * r < j + 2 * r`;
  every other statement omits it, which is stronger than the commission's standing hypotheses ("Take odd natural
  indices i < j …"). If one of them does need `i < j`, STOP and tell me — do not add it yourself. (b) Additions to
  the commission's explicit list: P1 (for every k ≤ τ, a wider range than k + 2 ≤ τ); P6; W1; W4; W12; the general
  forms S3 (k ≤ τ + 1) and S4 (k ≤ τ) beside the commissioned instance S5; T2 beside T3; W7–W10 state the four
  inequalities one by one beside W11. (c) T1 states both terminal alternatives under "the slide fails"; its first
  alternative does not use that premise. (d) S6's clauses `labelDifference (i + 2) (j + 2) = labelDifference i j`,
  `returnMask (i + 2) (j + 2) = returnMask i j` and `FirstSinglePass (i + 2) (j + 2) (τ - 2)` hold without the
  slide (S3–S5 say so); S6 is the commission's package for a successful slide.
- **Natural subtraction and division** appear as the commission writes them: `τ - 2`, `τ - 1`, `τ - k`,
  `(τ - 3) / 2`. Under W, `3 ≤ τ` (`firstSinglePass_three_le`; the commission: "Use 3 ≤ τ when rewriting natural
  subtractions.").
- **Timestamps.** `CompanionCell (lapIter r Parity.blank) x` means: x lies on a companion attached by the lap of the
  stage field at r. The criterion of P2/P3 at offset k reads the lap at i + k + 1; S1 reads the lap at i + 3; T1 the
  laps at i + 2 and i + 3; W1 the lap at i + (τ − 1); the record at r stores F0 for the lap at r and F1 for the lap
  at r + 1. The commission: "Keep the four shifted witnesses at their own timestamps."
- **W2** gives the two memberships as existential witnesses, each taken in its own record (the commission: "Exhibit
  membership in each record's π domain and compare its values at x."; "Respect the two visited-set arguments and
  the dependent domains of the stored π fields."). **W5/W6** state "the decisions differ" as `¬ (A ↔ B)` for the
  two records' F1 (F0) fields at x.
- **T2/T3.** For every r ≤ n: the ordered odd collision at (i + 2r, j + 2r), the original δ and M, a least offset
  τr with `τr + 2 * r = τ`, and for r < n the right-hand side of S1 at that pair, written with the ORIGINAL mask
  (this is the commission's "the proved one-step criterion licenses the next pair"). At r = n: the collision and
  `¬ BlankReturnDataEq (i + 2 * n + 2) (j + 2 * n + 2)`, then the terminal alternatives for τs with
  `τs + 2 * n = τ`. The terminal bound is `n ≤ (τ - 3) / 2`; n = 0 is permitted. T3 takes only O, L and D.
- Follow the commission's proof routes (its sections 2–5) step by step; they are requirements, not suggestions.
  §2 sufficiency: `stageRecord_toggleOn` with "both zero-count premises and the companion premise", the field
  relation and the visited-set relation of the previous milestone; necessity: "a mask cell on the indicated
  companion is off both relevant origin curves, hence lies in the stored parity domain. Use parity_eq_on_piDom, or
  the underlying record projections, and parity_toggleOn." §3: τ − 2 by `gammaCell_lap_confined` "at offset τ−1 and
  the zero counts below τ"; τ − 1 and τ by `exchanged_single_iff` "with the opposite symbol parities"; τ + 1 by
  `rotor_break`. §4: "Handle τ = 3 by the F1 witness at k = 2. For τ ≥ 4 use §2 at k = 2."; "Use
  labelDifference_shift and the definition of returnMask. Transport the contact witness and its minimality by
  reindexing SinglePass." §5: "Induction on the decreasing least offset suffices."; "In the first case take a
  singly passed contact cell and use confinement one lap earlier. In the second case use the failed slide
  criterion." Where you depart from a route, say where and why.
- **Section 6 of the commission (component persistence).** "Use component persistence only where a proof needs it."
  By my reading none of the 28 statements needs it: each has a direct proof from the stage and label laws. If you
  find that a proof does need a component argument, do not assume it: state precisely which membership equivalence
  you need (for a half-edge p with δ p = 1 and k ≤ τ), justify it "from untouched support cells during laps at
  offsets < τ and the actual label identities", and tell me. In the hand-back say for each module whether any proof
  uses a statement about `CurveConnected` across two stages (persistence) — the report must say so if the main
  proofs avoid it.
- **What must NOT be proved, stated or suggested**: persistence at τ + 1; persistence of unrelated components;
  admissibility of δ at a shifted stage from mask equality alone (at a shifted COLLISION, admissibility comes from
  that pair's own collision hypothesis through `labelDifference_admissible`); reflection; a general component
  classification; a reachability proof; any statement that a collision exists or does not exist; determination.
  The commission: "The stopping condition concerns the immediate +2 successor. It supplies no classification of
  arbitrarily later pairs. This reduction is conditional and is compatible with determination on R remaining open."
  A shifted discrepancy contradicts nothing about the original pair, and no module text may suggest that it does.

**D3 Documentation in the modules.** Each module opens with a docstring that says: new in the M2 plateau
terminal-sliding milestone of 2026-11-27; it changes no existing module, definition or theorem statement; what it
proves, with the exact offset ranges and timestamps; what it inherits (name the declarations); that every theorem
is CONDITIONAL on a collision (name the exceptions, if a helper has no collision hypothesis); what stays open
(whether any collision exists; determination on R) and what is outside this milestone (the list above).
`Terminal.lean` carries the three sentences of the commission quoted in the last note, in plain words. Every public
theorem has a docstring in plain words. End each module with `#print axioms` lines for its public declarations (as
the PlateauFirstContact modules do). Docstrings and comments must not contain the words `sorry`, `admit`, `axiom`
(singular), `native_decide`, `unsafe` or `implemented_by`, nor `#eval` or `#reduce`: the verifier's source scan
rejects them wherever they stand.

## Phase 1 — the four modules (the only repository change: four new files in one new directory)
0. Preflight, read-only: HEAD, branch, `git -C … --no-optional-locks status --porcelain` (expected 18 lines: the
   author's 17 untracked entries and `?? docs/m2_plateau_terminal_sliding_instruction_verbatim.md`), nothing staged;
   confirm `A` is empty; `lake env lean --version`. Log the clock.
1. Read the commission and `OPEN/*` in full; read `REPO/AGENTS.md` in full; read §5 of
   `docs/m2_plateau_first_contact_report.md` (lines 65–79) and what you need of its §§1–4; read the modules the
   commission names — `TurmiteLean/Highways/PlateauFirstContact/{Contact,StoppedShadow,Bounds}.lean`,
   `TurmiteLean/Highways/PlateauSeparation/Shadow.lean`, and `TurmiteLean/Parity/ReturnDataBridge.lean`,
   `StageRecord.lean`, `ChangeClassification.lean`, `ComponentToggle.lean`, `Companions.lean`,
   `DecisionDomains.lean` — and whatever else you need (named files only for `TurmiteLean/Parity`; rule 7). Read
   the actual theorem statements and the directly needed proofs; do not rely on the summaries in the reports or in
   this brief where a repository declaration exists.
2. Create `ShiftedData.lean`, `Witnesses.lean`, `Slide.lean`, `Terminal.lean` under
   `REPO/TurmiteLean/Highways/PlateauTerminalSliding/` and prove D2. Compile one process at a time:
   `nice -n 19 lake build TurmiteLean.Highways.PlateauTerminalSliding.ShiftedData`, then `…Witnesses`, `…Slide`,
   `…Terminal`; keep the final successful output of each in `A/build_<Module>.txt`. Then compile each final module
   explicitly, one at a time: `nice -n 19 lake env lean TurmiteLean/Highways/PlateauTerminalSliding/<Module>.lean`,
   output in `A/lean_<Module>.txt`. Record every warning verbatim; the final modules compile without warnings. No
   `set_option` that silences a linter.
3. Conformance, by your own run: `A/conform.lean` imports the root (`…PlateauTerminalSliding.Terminal`) and
   contains, for every row P1–T3 of D2, `example : <the proposition exactly as in OPEN/targets_fixed.lean> :=
   @<name>` (inside the namespace, with the same `open`s), plus `#check @<name>` and `#print axioms <name>` for
   every public declaration of the four modules (helpers and helper definitions included). Generate the examples
   from the targets file by script, not by retyping. Run `nice -n 19 lake env lean A/conform.lean >
   A/conform_out.txt`. Allowed: `propext`, `Classical.choice`, `Quot.sound` only.
4. Inventory by defining module, by your own run: `A/inventory.lean` imports the root and lists, sorted, every
   constant of the environment whose DEFINING MODULE is one of the four new modules (private and generated auxiliary
   constants included), each with its kind (theorem, definition, …) and its module — the technique of
   `scripts/plateau_first_contact/KernelAudit.lean`, which you may read. Output `A/inventory_out.txt`. Report the
   total, the count per module, and EVERY constant whose name does not begin with
   `TurmiteLean.Highways.PlateauTerminalSliding.` (for instance an equation lemma that Lean generated on demand for
   a library definition): the later audit must know them.
5. Scans by script → `A/scan.txt`: the four modules contain none of the words of D3's last sentence and no
   `set_option`; list every `decide`, `rfl`, `simp`, `omega` call whose goal mentions a numeral index of `lapIter`,
   `visitedIter`, `visitCount`, `historyParity` or `stageRecord` — there should be none beyond offsets added to
   variables — each with its line and what it proves.
6. State check, read-only: `git -C … --no-optional-locks status --porcelain` (the new
   `TurmiteLean/Highways/PlateauTerminalSliding/` directory as untracked, the verbatim record, the author's 17
   entries; nothing else), `git -C … diff --stat` (empty: no tracked file changed), nothing staged.

## Later phases (do NOT start them; each needs my go-ahead)
An audit stage for the four modules (fresh scripts under `scripts/plateau_terminal_sliding/`), ONE run of record of
the repository verification into a fresh evidence destination with the eleven inherited outputs compared byte for
byte against `docs/m2_plateau_first_single_pass_evidence/`, the correspondence table and the report. The focused
exporter and nanoda check from an isolated final-source snapshot is run by the session; you run no build while it
runs. Then the documents, read adversarially by the other party on scratch copies before anything is placed —
MATERIAL findings stop a placement, WORDING findings are recorded and reported — final checks and ONE local commit
of explicit paths. The commission asks that the hand-back "credit proof authors, reviewers and tool-generated
outputs accurately": keep your logs so that each file's maker can be named.

## Hand-back 1 (through your final message; concise)
First line `PHASE 1 COMPLETE: four modules compiled; nothing staged` or `STOPPED: …`. Then, each on its own: the
modules (lines, bytes, sha256); what compiled, with times and every warning; conformance (how many `example`s, all
accepted or which not); the axioms found; the inventory (total, per module, every constant outside the namespace);
every helper lemma and helper definition with its statement; each import list; where a proof departs from the
commission's route; whether any proof uses component persistence (per module); every use listed by the scan of step
5; any target not achieved exactly as fixed, with the first missing implication; any design objection; any note of
this brief that is wrong; anything in the commission that this brief gets wrong; every failure, rerun, breach and
harness display with its clock reading; what you did NOT do.
