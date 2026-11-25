# Brief — M2 plateau reduction (branch `lean/m2-plateau-reduction-2026-11-25`): Phases 1 and 2

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_pr.txt` (272 lines; its first and
last lines are a code fence). READ IT IN FULL FIRST: where this brief and the commission differ, the commission wins
and you tell me. This brief carries no authority of its own beyond the commission. Nothing here authorises a push, a
tag, an amend, a merge, a change of an existing definition or theorem statement, or any network use.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (the only writable project tree; the branch is created; HEAD is
  `d63245ca9a05aa0c9576e9ae7a532f96d553237b`, the commission's expected HEAD).
- `SP` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad`
- `A` = `SP/pr` (YOUR scratch; empty now). `OPEN` = `SP/pr_inputs_open` (read-only: this brief, the commission,
  `targets_fixed.lean` with its output `targets_fixed_out.txt`, `closure_candidate_modules.txt`).
- `B` = `SP/baseline_pr` (read-only hash lists taken before any work: `tracked.sha256` 5,850 files,
  `archives_tracked.sha256` 5,214 files of 98 directories, `untracked.sha256` 1,514 files).

## Rules (each applies from your first tool call; a breach is logged at once in `A/conduct.txt` and reported)
1. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && `. No other top-level `cd`. Absolute paths.
2. ONE tool call per message. Never two.
3. `python3 -I` only. Your own scripts may read, compare, hash, count, search and write under `A` (and, from Phase 2
   on, the files this brief names under `REPO`). They start no other process except `lean`/`lake` under rule 9.
4. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean …`, written out in full, no option before `-C`. In
   Phases 1 and 2 git is READ-ONLY (status with `--no-optional-locks`, diff, log, ls-files, rev-parse, cat-file,
   show). No add, commit, stash, switch, checkout, restore, reset, clean, branch change, config.
5. NO NETWORK: no ssh, scp, rsync, curl, wget, git fetch/pull/push/clone, no package installs. The M5 is never
   contacted; no M5 source is fetched or needed (commission section 7).
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd, git.
7. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them. Never give a wildcard or a directory to a content command
   (grep, sed, cat, wc, head, awk, a Python walk) over `TurmiteLean/`, `TurmiteLean/Parity`, `Phase2` or `Phase3`: name
   files one by one, taking names from `git ls-files | grep -v Replay`. Importing a module whose import chain passes
   through a closed module is fine (Lean loads the compiled file; nobody reads the source): the chain of
   `TurmiteLean.Parity.EqualVisitedDuration` names `ReplayTraversal`. `TurmiteLean/Highways/` (and the new
   `TurmiteLean/Highways/Plateau/`) may be read with wildcards.
8. `OPEN` and `B` are read-only. Nothing under `/Users/liamwelsh/.codex/` is read, written or executed by you.
9. Lean and Lake: run them only with the repository as working directory (`lean-toolchain` pins
   `leanprover/lean4:v4.34.1`; check `lean --version` once and log it). No toolchain or dependency change, no
   `lake update`, no `lake clean`. ONE build or checker process at a time, ALWAYS as `nice -n 19 …`; never start a
   second while one runs. Use the Bash tool's timeout (up to 600000 ms); if a build needs longer, run it in the
   background and wait for its completion notice — no polling loops, no parallel work that compiles.
10. Commission section 8, to the letter. No `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`,
    `implemented_by`. No `#eval` or `#reduce` anywhere. No new concrete positive-stage or tour calculation — not in a
    proof, not in a probe, not in a negative control: no `decide`, `rfl`, `simp` or `norm_num` that evaluates the
    orbit, a return time, a lap, a tour index, a first-hit time or an area at a concrete positive time or index
    (`T 1`, `L 0`, `fast 3`, `H4 2`, `tour 5`, …). Allowed: symbolic proofs; the initial state and rank zero
    (`fast 0`, `T 0`, `area w 0`, `H4 0`, `H4 1 = 0`, `Z 0`) exactly as the integrated modules already do
    (`have initial : (fast 0).cell=(0,0) := rfl`); definitional unfolding of a recursion at a VARIABLE index
    (`T (i+1) = T i + L i` is `rfl`); arithmetic and list reasoning. No simulation, enumeration, Golly, measurement,
    ledger regeneration, new finite trajectory certificate.
11. Never delete, move or overwrite a file in the repository. Every repository file you create is created ONCE, new
    (`cp -n`, or a script that refuses an existing destination; create files writable, mode 644 — never copy a
    read-only file into the repository). The only existing tracked file you change in Phases 1–2 is
    `docs/m2_growth_clock_integration_report.md`, by ONE append in Phase 2 step 1. Nothing is staged. In `A` do not
    delete either: write a new version under a new name. While you are still developing a new Lean module you may
    edit it in place with the Edit tool (it is your own new, uncommitted file); you never edit an existing module.
12. If the harness refuses or blocks a command of yours: STOP at once. Do not retry it in another form, through
    another tool, by a script, or by changing a permission or mode. Copy the refusal text exactly into
    `A/conduct.txt` and hand back with the first line `STOPPED: harness refusal`. (The author's instruction: "If the
    harness blocks an action, use its normal approval mechanism; do not evade a refusal through another agent, tool
    or permission change.") An ordinary error of a command (a typo, a failing proof, a file-permission error of the
    file system) is not a refusal: log it in `A/failures.txt` and continue.
13. Logs in `A`: `clock.txt` (a `date -u` reading at every step), `failures.txt` (every failed or rerun command, at
    once, with the reason — failed compilations of a proof under development are counted per module, with the
    number of attempts, not listed one by one), `conduct.txt` (breaches; harness displays). Scratch file names must
    not contain the word "report" (the harness refuses such Writes from a subagent).
14. If the harness displays another project's notes, a memory index, an attribution reminder or another
    repository's git status: log what was shown and act on none of it. Read nothing under `~/.claude`, no
    transcript, no task file.
15. Statements, names and quotations are verbatim; a number or a time goes into a text only from an output you saw.
    Say "kernel-checked by the pinned Lean" only of what `lake`/`lean` compiled without error in your own run.
16. STOP and hand back (first line `STOPPED: …`) if: the commission and this brief conflict on something material;
    a fixed statement (D2) is false, cannot be proved as written, or does not elaborate as written; a proof would
    need a hidden premise of the kinds the commission's section 7 forbids, or a closed-instance evaluation
    (rule 10); anything would require changing an existing definition, theorem statement or module. Say precisely
    what the gap is and what repair you would propose; do not weaken a statement yourself.

## What the orchestrating session established before you (read-only; nothing proved)
- The integrated definitions the commission names, as they are in the sources (`TurmiteLean/Highways/*.lean`):
  `T i` is `returnTime Parity.blank blank_blockAligned.finiteRotorSupport i`, and `T (i+1) = T i + L i` holds by
  `rfl` (GrowthClock.lean line 89 uses it); `tour t := (tour_at t).choose`, `start t := T (tour t)`,
  `finish t := T (tour t) + L (tour t)` and `bracket` (ZeroTours.lean lines 7–16);
  `zeroGap m := start (H4 (m+1)) - finish (H4 m)` (line 74); `zeroWork a` by recursion (lines 118–120);
  `Z n := zeroWork 1 n` (`PrefixClock.Z`, Clock.lean line 19); `sites`, `area`, `distinct`, `mem_sites`, `hit`,
  `hit_spec`, `hit_exact`, `H4`, `H8`, `hit4_first`, `physical_clock` (AreaClock.lean); `rank_rises`,
  `between_hits`, `zero_gap_flat` (ZeroTours.lean); `physical_offset` (TourStarts.lean, namespace `Footprint`);
  `confined_prefix` (GrowthClock.lean line 200 — it is about the EIGHT-colour walker `slow`);
  `sharp_zero_clock`, `sharp_zero_area` (EdgeClock.lean lines 340, 354); `seen_at_return` (VisitedBridge.lean).
  Private helpers there (`clock_mono`, `index_unique`, `after_return`, `clock_monotone`) are private: prove what you
  need again in the new modules, or use the library's public `returnTime_lt_of_lt`
  (`TurmiteLean/Parity/BoundedReturns.lean` line 72).
- The library module `TurmiteLean/Parity/EqualVisitedDuration.lean` (85 lines): `equal_visited_returns_index_pos`,
  `equal_visited_returns_confined`, `equal_visited_returns_duration_lt` (visited sets equal AS FUNCTIONS; any
  duplicate-free list presenting the common set; bound `2 * L.length * 4 ^ L.length`).
  `BlankReturnDataEq` is in `TurmiteLean/Parity/ReturnDataBridge.lean` (line 57; its first conjunct is the equality
  of the two visited functions; `blankReturnDataEq_symm`), `OddBlankReturnDataInjective` in
  `TurmiteLean/Parity/ReturnDataInjectivity.lean` (line 47; not needed as an import).
- `OPEN/targets_fixed.lean` states every target of D2 as a proposition under `#check`, after the three definitions
  and before/after the four predicates. I ran it once (`nice -n 19 lake env lean`, exit 0, no error, no warning,
  output `OPEN/targets_fixed_out.txt`): every statement ELABORATES against the baseline. Nothing in it is proved.
- Import closure by import lines (`OPEN/closure_candidate_modules.txt`, 178 modules, plus whatever lies behind the
  closed `ReplayTraversal`, which I did not open): the nine growth-clock modules and their 51 library modules, and
  118 further library modules reached through `EqualVisitedDuration` and `ReturnDataBridge`. All are existing
  modules of the baseline with compiled files in `.lake`; none is to be changed.

## Design decisions (mine; if your analysis shows one is wrong, say so with evidence — do not deviate silently)
**D1 Destination.** A new subdirectory `REPO/TurmiteLean/Highways/Plateau/` with exactly three modules, all in
namespace `TurmiteLean.Highways.Plateau`, each with
`open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Footprint PrefixClock` as needed:
- `Geometry.lean` (module `TurmiteLean.Highways.Plateau.Geometry`): plateau geometry and visitedness — the three
  definitions, the endpoint identities, commission 4A, 4B (with the three cases), 4C. Imports:
  `TurmiteLean.Highways.ZeroTours`, `TurmiteLean.Highways.VisitedBridge`,
  `TurmiteLean.Parity.EqualVisitedDuration`, `TurmiteLean.Parity.ReturnDataBridge` (add another existing module
  only if a proof needs it; say which and why).
- `Exponential.lean` (`…Plateau.Exponential`): commission 5. Imports Geometry and `TurmiteLean.Highways.EdgeClock`
  (or less, if less suffices).
- `Polynomial.lean` (`…Plateau.Polynomial`): commission 6. Imports Geometry and `TurmiteLean.Highways.EdgeClock`.
  It does not import Exponential (the reduction does not use the exponential bounds).
Why a subdirectory: the verifier's existing growth-clock stage takes its declarations and its source scan from
`TurmiteLean/Highways/*.lean` (not recursive) and audits what its two roots import. One level down, the new modules
leave that stage and its two output files byte-identical — this is how every prior growth-clock signature and
kernel record is preserved — and get a stage of their own (a later phase). `TurmiteLean.lean`,
`TurmiteLean/Parity/All.lean`, every existing module, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`
stay unchanged; no aggregator module.

**D2 The fixed statements.** `OPEN/targets_fixed.lean` is the specification. Copy the three definitions and the
four predicates into the modules EXACTLY as written there (add docstrings), and prove every `#check`ed proposition
as a theorem under the name below, with the proposition's hypotheses as arguments in the same order (so that
`@name` has exactly the checked proposition as its type, up to binder names). In the order of the file:

| # | name | module | commission |
|---|---|---|---|
| G1 | `finish_eq_T_firstReturn` | Geometry | §3 endpoint identity |
| G2 | `start_eq_T_lastReturn` | Geometry | §3 endpoint identity |
| G3 | `zeroGap_eq` | Geometry | §3 (consequence) |
| A1 | `footprint_nodup` | Geometry | §4A |
| A2 | `footprint_length` | Geometry | §4A |
| A3 | `mem_footprint` | Geometry | §4A |
| B1 | `area_of_mem_interval` | Geometry | §4B (one direction, no positivity of the return needed) |
| B2 | `area_eq_iff_mem_interval` | Geometry | §4B |
| B3 | `area_eq_iff_presented` | Geometry | §4B |
| B4 | `plateau_correspondence` | Geometry | §4B, all three conclusions together |
| K1 | `firstReturn_le_lastReturn_succ` | Geometry | §4B cases |
| K2 | `empty_iff_same_tour` | Geometry | §4B, a_m > b_m |
| K3 | `empty_no_return` | Geometry | §4B, a_m > b_m |
| K4 | `singleton_return` | Geometry | §4B, a_m = b_m |
| K5 | `proper_interval` | Geometry | §4B, a_m < b_m |
| K6 | `zeroGap_eq_zero_iff` | Geometry | §4B, the warning about zeroGap m = 0 |
| C1 | `presenting_length` | Geometry | §4C (every presenting list has length A(T i)) |
| C2 | `equal_visited_same_plateau` | Geometry | §4C |
| C3 | `odd_collision_same_plateau` | Geometry | §4C, conditional corollary |
| E1 | `zeroGap_lt` | Exponential | §5 |
| E2 | `Z_zero` | Exponential | §5 |
| E3 | `three_Z_lt` | Exponential | §5 |
| E4 | `first_hits_le` | Exponential | §5 |
| E5 | `time_lt_area_exp` | Exponential | §5 |
| P1 | `gap_of_equalVisited` | Polynomial | §6A, explicit constant (same C, same q) |
| P2 | `equalVisited_of_gap` | Polynomial | §6A, explicit constant (same C, same q) |
| P3 | `zeroWork_of_gap` | Polynomial | §6B, explicit constant (same C, exponent q+1) |
| P4 | `gap_of_zeroWork` | Polynomial | §6C, explicit constant (same B, same p) |
| P5 | `timeArea_of_zeroWork` | Polynomial | §6D, explicit constant (2*B+2, same p; needs 1 ≤ p) |
| P6 | `zeroWork_of_timeArea` | Polynomial | §6D, explicit constant (same K, same p) |
| Q1 | `equalVisitedBound_iff_gapBound` | Polynomial | §6A |
| Q2 | `gapBound_imp_zeroWorkBound` | Polynomial | §6B |
| Q3 | `zeroWorkBound_imp_gapBound` | Polynomial | §6C |
| Q4 | `zeroWorkBound_iff_timeAreaBound` | Polynomial | §6D |
| Q5 | `polynomial_bounds_equivalent` | Polynomial | §6E |

Notes on the specification (mine; check them, and tell me if one is wrong):
- G1–G3, A1, A3 and K6 are stated for EVERY m: they need no positivity. A2, B1–B4, K1–K5 carry `0 < m`; B2–B4,
  K3, K4 and C1 carry the positive-return hypothesis `0 < i` (at i = 0 the inclusive area is 1 but the stored
  visited set is empty, and `firstReturn 1 = 1`). `Seen` is the inclusive footprint, `visitedIter` the stored,
  strict one: use `VisitedBridge.seen_at_return` only with its hypothesis `0 < i`.
- Set equalities come from monotonicity of the footprint PLUS equal finite cardinalities of duplicate-free lists
  (commission 4A); equal cardinalities alone are never used as equality of sets.
- C2 derives `0 < i` from `equal_visited_returns_index_pos`; it is a conclusion, not a hypothesis. C3's two oddness
  hypotheses match the determination target and are not needed by the proof: if the linter reports them unused,
  name the binders with a leading underscore and say so in the docstring; no `set_option` that silences a linter.
  C3 is conditional: it asserts neither that such a pair exists nor that none exists, and neither proves nor
  refutes determination; its docstring says exactly that. (Commission 4C's sentence "It must assert no collision
  exists" is read by me as: it must not assert that a collision exists — and it asserts no non-existence either.)
- Q1–Q3 are stated for every exponent (the commission asks them for exponents ≥ 1; the proofs need no such
  hypothesis, and the stronger statement is given — the correspondence table will say so). Q4 and P5 need `1 ≤ p`
  (absorbing the linear term `2*n` into `n ^ p`). Q5 is the commission's 6E.
- E4 goes through `confined_prefix` for the eight-colour walker with the carrier of the cells seen before the
  first hit of rank n+1 (justify in the docstring why every earlier time lies in that carrier and how the strict
  prefix bound becomes the non-strict first-hit bound; n = 0 separately), and `H4 ≤ H8` through
  `physical_clock`/`physical_offset`. It does NOT follow from `sharp_zero_clock` with E3 (that would give 32/3).
- E3 at n = 0 would read 0 < 0: that is why `Z_zero` is separate and E3 carries `0 < n`.
- No predicate of §6 is proved or refuted anywhere; nothing in the modules may suggest that one holds.
- Helper lemmas are allowed (private or public; report every one with its statement). No helper hypothesis may be
  determination, injectivity, an oracle for history/counters/index/trajectory, an authenticity, plateau-existence
  or endpoint-equality assumption, or a uniform polynomial bound (commission section 7).

**D3 Documentation in the modules.** Each module opens with a docstring that says: new in the M2 plateau-reduction
milestone of 2026-11-25; what it proves; what it inherits (the integrated clock and footprint results, the
library's duration theorem); what stays open. Geometry's docstring states that `footprint m` (D_m) is a
mathematical canonical presentation, not an additional M6 input and not an executable construction from stored
data, and names the three cases (empty, singleton, proper interval) and the warning about `zeroGap m = 0`.
Exponential's states that these bound actual durations and discovery times and are not the older
bounded-representative theorem. Polynomial's states that the four predicates are OPEN properties, that the module
proves reductions between them and none of them, where constants and exponents change, and that `TimeAreaBound` is
a positive-power lower bound on the visited area — not an exact growth law, not a two-sided Θ statement, not the
conjectured 7/12 exponent. Every public theorem has a docstring in plain words. End each module with
`#print axioms` lines for its public theorems (as the integrated modules do).

## Phase 1 — the correction section, as a DRAFT in scratch (no repository change at all)
0. Preflight, read-only: HEAD, branch, `git --no-optional-locks status --porcelain` (expected 18 lines: the author's
   17 untracked entries — `backups/` and sixteen `docs/postrelease_*` — and
   `?? docs/m2_plateau_reduction_instruction_verbatim.md`), nothing staged, `lean --version`; confirm `A` is empty.
   Log the clock.
1. Read the commission and `OPEN/*` in full. Read `REPO/docs/m2_growth_clock_integration_report.md` in full
   (287 lines, 47,242 bytes, sha256 `2332055623cb97806fa2887d6a681be21262f26c063651b5bc8df50be0266bf7`; it ends
   with a line feed).
2. Draft the section to be appended, as `A/correction_section_v1.md` (commission section 2):
   - It begins with one empty line and a heading that labels it as review corrections appended on 2026-11-25 by the
     plateau-reduction milestone; it says that everything above it is the report as committed in `d63245ca…`,
     unchanged byte for byte (47,242 bytes, the sha256 above), and that the preceding commit is not amended.
   - Attribution: the corrections come from the independent Codex review of the integration, as the author reported
     it in the commission of 2026-11-25. Neither Claude party took part in that review or has seen its material:
     say so, and repeat nothing about the review beyond the commission's own words (section 1 and section 2).
   - They qualify paper statements (Summary items 3–4, sections 3.2, 3.5 and 4); they do not repair a defect in the
     integrated Lean proofs. Say this in the commission's terms.
   - (a), (b), (c): for each, quote the affected sentence(s) exactly, with the line number(s) in the unchanged
     report, then give the corrected statement. Use the commission's replacement sentence for (a) verbatim. Find
     EVERY place the report makes the corrected claim (Summary and body), not only the first.
   - Do not state as proved anything that this milestone has not yet proved: the section qualifies paper
     statements. One closing sentence may say that the milestone which appends the section formalises the plateau
     correspondence and that its report `docs/m2_plateau_reduction_report.md` says what was proved.
   - Plain prose in the report's style; no new claim beyond the three corrections.
3. Check your draft against the commission line by line and against the report (every quotation by a script:
   each quoted string must occur at the stated line). Output in `A/correction_check.txt`.
4. Hand back (Hand-back 1). Do NOT append yet, and do not create any Lean file: I review the draft first.

## Phase 2 — only after my go-ahead, which will pin the exact bytes to append
1. Append the reviewed section to `REPO/docs/m2_growth_clock_integration_report.md` by ONE script run that
   (i) checks the report's sha256 is the one above, (ii) appends exactly the pinned bytes, (iii) checks that the
   first 47,242 bytes of the result have that same sha256, and prints the new size and hash. Nothing else in the
   repository changes before this append.
2. Read the integrated modules and the library statements you need (named files only; rule 7).
3. Create `Geometry.lean`, `Exponential.lean`, `Polynomial.lean` under `REPO/TurmiteLean/Highways/Plateau/` and
   prove D2. Compile one process at a time: `nice -n 19 lake build TurmiteLean.Highways.Plateau.Geometry`, then
   `…Exponential`, then `…Polynomial`; keep the final successful output of each in `A/build_<Module>.txt`. Record
   every warning verbatim; the final modules compile without warnings.
4. Conformance, by your own run: `A/conform.lean` imports the two roots (`…Plateau.Exponential`,
   `…Plateau.Polynomial`) and contains, for every row of D2, `example : <the proposition exactly as in
   OPEN/targets_fixed.lean> := @<name>` (inside the namespace, with the same `open`s), plus
   `#check @<name>` and `#print axioms <name>` for every public declaration of the three modules (definitions and
   helpers included). Run `nice -n 19 lake env lean A/conform.lean > A/conform_out.txt`. Allowed axioms:
   `propext`, `Classical.choice`, `Quot.sound` only.
5. Scans by script → `A/scan.txt`: the three modules contain no `sorry`, `admit`, `axiom`, `native_decide`,
   `unsafe`, `implemented_by`, `#eval`, `#reduce`, `set_option`; list every `decide`, `rfl`, `simp`/`omega` call
   whose goal mentions a numeral index of `T`, `L`, `fast`, `slow`, `tour`, `H4`, `H8`, `area`, `Z`, `zeroGap`
   (the allowed initial-state and rank-zero uses), each with its line and what it proves.
6. State check, read-only: `git --no-optional-locks status --porcelain` (the new `TurmiteLean/Highways/Plateau/`
   directory as untracked, the report as modified, the verbatim record, the author's 17 entries; nothing else),
   `git diff --stat` (one file, additions only), nothing staged; the first 47,242 bytes of the report unchanged.

## Later phases (do NOT start them; each needs my go-ahead)
3: an additive verifier stage for the three modules (scripted edit of `scripts/verify_parity.sh`, new files under
`scripts/plateau/`, the previous evidence directory added to the protected list), refusal rehearsal on a replica,
ONE run of record into `docs/m2_plateau_reduction_evidence`, byte-identity checks of the Parity and growth-clock
outputs against `docs/m2_growth_clock_integration_evidence`, the theorem correspondence table. C: the focused
nanoda audit (run by the session). 4: the documents, each reviewed on scratch copies before it is placed once.
5: final checks and ONE local commit of explicit paths.

## Hand-back 1 (through your final message; concise)
First line `PHASE 1 COMPLETE: correction section drafted in scratch; no repository change` or `STOPPED: …`. Then:
the draft's path, lines, bytes, sha256; for (a), (b), (c) the report lines affected (all of them) and one line on
what the draft says; any point where the commission's wording left you a choice, and the choice you made; anything
in the commission that this brief gets wrong; failures, breaches and harness displays with their clock readings;
what you did NOT do.

## Hand-back 2 (after Phase 2)
First line `PHASE 2 COMPLETE: section appended, three modules compiled; nothing staged` or `STOPPED: …`. Then, each
on its own: the append (old and new size and sha256, prefix check); the modules (lines, bytes, sha256); what
compiled, with times and every warning; conformance (how many `example`s, all accepted or which not); the axioms
found; every helper lemma with its statement; every use listed by the scan of step 5; any target not achieved
exactly as fixed, with the precise gap; any design objection; every failure, rerun, breach and harness display
with its clock reading; what you did NOT do.
