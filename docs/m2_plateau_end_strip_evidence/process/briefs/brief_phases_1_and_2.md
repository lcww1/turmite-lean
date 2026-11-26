# Brief — M2 plateau end-strip separation (branch `lean/m2-plateau-end-strip-2026-11-26`): Phases 1 and 2

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_pes.txt` (300 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of an
existing Lean source, definition or theorem statement, or any network use.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (the only writable project tree; the branch is created; HEAD is
  `fa03343ad3e7857ca905dfbb0b0a23345d064240`, the commission's expected baseline).
- `SP` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad`
- `A` = `SP/pes` (YOUR scratch; empty now). `OPEN` = `SP/pes_inputs_open` (read-only: this brief; the commission;
  `targets_fixed.lean` with its output `targets_fixed_out.txt`; `codex_review_RESULT.json`, my byte copy of the Codex
  review record the commission names, sha256 `3831ce2fe423d37d634949b8ae200c29252d821859bcdfcc8340ab33a848db9f`).
- `B` = `SP/baseline_pes` (read-only hash lists taken before any work: `tracked.sha256` 6,099 files,
  `archives_tracked.sha256` 5,452 files of 100 directories, `untracked.sha256` 1,514 files).

## Rules (each applies from your first tool call; a breach is logged at once in `A/conduct.txt` and reported)
1. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && `. No other `cd` anywhere in a command, not
   in a subshell and not inside a script of yours. Absolute paths.
2. ONE tool call per message. Never two.
3. `python3 -I` only. Your own scripts may read, compare, hash, count, search and write under `A` (and, from Phase 2
   on, the files this brief names under `REPO`). They start no other process except `lean`/`lake` under rule 9.
4. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean …`, written out in full, no option before `-C`. In
   Phases 1 and 2 git is READ-ONLY (status with `--no-optional-locks`, diff, log, ls-files, rev-parse, cat-file,
   show). No add, commit, stash, switch, checkout, restore, reset, clean, branch change, config. Never put an
   e-mail placeholder (`%ae`, `%ce`, `%aE`, `%cE`) or a bare `--format=fuller`/`--pretty=fuller` in a git command.
5. NO NETWORK: no ssh, scp, rsync, curl, wget, git fetch/pull/push/clone, no package installs. The M5 is never
   contacted; no source is fetched.
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd,
   git, find — the commission says "Do not ... access the vant-hunts or Turmites reference trees".
7. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them. Never give a wildcard or a directory to a content command
   (grep, sed, cat, wc, head, awk, a Python walk) over `TurmiteLean/`, `TurmiteLean/Parity`, `Phase2` or `Phase3`: name
   files one by one, taking names from `git ls-files | grep -v Replay` (filtering the OUTPUT of a walk is not enough:
   build the file list first). Importing a module whose import chain passes through a closed module is fine (Lean
   loads the compiled file; nobody reads the source). `TurmiteLean/Highways/` and its subdirectories may be read with
   wildcards.
8. `OPEN` and `B` are read-only. Nothing under `/Users/liamwelsh/.codex/` is read, listed, written or executed by
   you: the review record reaches you only as the byte copy in `OPEN`. Read nothing under `~/.claude`, no transcript,
   no task file.
9. Lean and Lake: run them only with the repository as working directory (`lean-toolchain` pins
   `leanprover/lean4:v4.34.1`; check `lean --version` once and log it). No toolchain or dependency change, no
   `lake update`, no `lake clean`. ONE build or checker process at a time, ALWAYS as `nice -n 19 …`; never start a
   second while one runs. Use the Bash tool's timeout (up to 600000 ms); if a build needs longer, run it in the
   background and wait for its completion notice — no polling loops, no parallel work that compiles. In Phase 1 you
   run no `lean` and no `lake` at all.
10. Commission section 9, to the letter. No `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`,
    `implemented_by`. No `#eval` or `#reduce` anywhere. No new module, probe, control or scratch calculation
    constructs or evaluates a concrete stage: no `decide`, `rfl`, `simp`, `omega` or `norm_num` whose goal evaluates
    a lap, a field `lapIter n …`, a visited set `visitedIter n …`, a visit count, a return time, a tour index, a
    first-hit time, `firstReturn`, `lastReturn` or an area at a concrete numeral index or time. Allowed: symbolic
    induction; arithmetic; case analysis on the bounded OFFSET k (k = 0, 1, 2, 3, 4 added to the VARIABLE indices i
    and j — the commission: "An offset k=0,1,2,3,4 applied at variable i is not permission to calculate a concrete
    blank stage"); definitional unfolding of a recursion at a variable index. Do not evaluate a discovery time or a
    return. No simulation, replay experiment, Golly run, trajectory enumeration, benchmark or empirical measurement.
11. Never delete, move or overwrite a file in the repository. Every repository file you create is created ONCE, new
    (`cp -n`, or a script that refuses an existing destination; mode 644 — never copy a read-only file into the
    repository). The only existing tracked file you change in Phases 1–2 is
    `docs/m2_plateau_separation_audit_report.md`, by ONE append in Phase 2 step 1. Nothing is staged. In `A` do not
    delete either: write a new version under a new name. While you are still developing a new Lean module you may
    edit it in place with the Edit tool (it is your own new, uncommitted file); you never edit an existing module.
12. If the harness refuses or blocks a command of yours: STOP at once. Do not retry it in another form, through
    another tool, by a script, or by changing a permission or mode; do not ask me to run it for you. Keep what you
    had prepared, copy the refusal text exactly into `A/conduct.txt` and hand back with the first line
    `STOPPED: harness refusal`. (The commission: "If a tool refusal prevents an action, preserve the prepared result
    and report the refusal without bypassing it.") An ordinary error of a command (a typo, a failing proof, a
    file-system permission error) is not a refusal: log it in `A/failures.txt` and continue.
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
    your own run. Count from a list, never from memory; when you write "all", "every", "only" or a count, the
    sentence is an exhaustive claim that you have checked as such.
16. STOP and hand back (first line `STOPPED: …`) if: the commission and this brief conflict on something material;
    a fixed statement (D2) is false, cannot be proved as written, or does not elaborate as written; a proof would
    need one of the assumptions the commission's sections 4 and 8 forbid, or a concrete-stage evaluation (rule 10);
    anything would require changing an existing definition, theorem statement or module. Say precisely what the gap
    is and what repair you would propose; do not weaken a statement yourself.

## What the orchestrating session established before you (read-only; nothing proved)
- The declarations the argument uses, as they stand in the sources at the baseline (line numbers from my displays;
  check each before you rely on it):
  - `TurmiteLean/Highways/Plateau/Geometry.lean` (namespace `TurmiteLean.Highways.Plateau`; it writes
    `Parity.blank`, because inside `TurmiteLean.Highways` the bare name `blank` is `TurmiteLean.Highways.blank` of
    `WordWalker.lean`): `firstReturn` (55), `lastReturn` (57), `footprint` (60), `T_le_of_le` (65), `T_lt_iff` (72),
    `T_le_iff` (82), `le_tour_iff` (92), `tour_mono` (104), `area_of_mem_interval` (204),
    `area_eq_iff_mem_interval` (212), `area_eq_iff_presented` (232), `plateau_correspondence` (258),
    `firstReturn_le_lastReturn_succ` (270), `empty_iff_same_tour` (277), `proper_interval` (311),
    `equal_visited_same_plateau` (350), `odd_collision_same_plateau` (383).
  - `TurmiteLean/Highways/TourStarts.lean`, namespace `TurmiteLean.Highways.Footprint`: `discovery_tour_even` (43).
    `TurmiteLean/Highways/ZeroTours.lean`, namespace `TurmiteLean.Highways.ZeroTours`: `tour` (7), `start`,
    `finish` (8–9), `bracket` (11), `rank_rises` (18). `TurmiteLean/Highways/AreaClock.lean`: `H4` (109).
    `TurmiteLean/Highways/GrowthClock.lean`: `T` (11).
  - `TurmiteLean/Parity/ReflectionReturns.lean`: `blank_returns_classification` (162–179).
    `TurmiteLean/Parity/AdmissibleChange.lean`: `AdmissibleChange` (63), `changeMask` (78), `changedField` (82,
    `toggleOn σ (changeMask δ)` by definition), `changeMask_visitCount_zero` (173),
    `changeMask_visitCount_lap_zero` (179), `changeMask_not_companion` (186).
    `TurmiteLean/Parity/ComponentToggle.lean`: `toggleOn` (81), `visitCount_toggleOn` (229),
    `lapSymbols_toggleOn` (240). `TurmiteLean/Parity/Companions.lean`: `GammaCell` (38), `CompanionCell` (41),
    `gammaCell_iff` (43), `not_gammaCell_iff` (46), `gammaCell_lap_confined` (117).
    `TurmiteLean/Parity/Lap.lean`: `lapSymbols` (84), `lapVisited` (88). `TurmiteLean/Parity/Transport.lean`:
    `lapIter` (57), `visitedIter` (61). `TurmiteLean/Parity/Returns.lean`: `blank` (44), `emptyVisited` (51),
    `lapIter_succ'` (112), `visitedIter_succ'` (117). `TurmiteLean/Parity/ReturnDataBridge.lean`:
    `BlankReturnDataEq` (57), `blankReturnDataEq_iff` (64), `blankReturnDataEq_symm` (76).
- `OPEN/targets_fixed.lean` states every target of D2 as a proposition under `#check`, after two reference
  definitions. I ran it once (`lake env lean`, exit 0, no error, no warning, output `OPEN/targets_fixed_out.txt`,
  32 propositions): every statement ELABORATES against the baseline. Nothing in it is proved.
- The verifier `scripts/verify_parity.sh` (249 lines) has three stages (Parity; the growth-clock modules
  `TurmiteLean/Highways/*.lean`, not recursive; the plateau modules `TurmiteLean/Highways/Plateau/*.lean`). A
  sibling directory `TurmiteLean/Highways/PlateauSeparation/` is seen by none of them, so their six output files
  stay as they are; the new modules get a stage of their own in a later phase.

## Design decisions (mine; if your analysis shows one is wrong, say so with evidence — do not deviate silently)
**D1 Destination.** A new directory `REPO/TurmiteLean/Highways/PlateauSeparation/` with exactly three modules, all in
namespace `TurmiteLean.Highways.PlateauSeparation`:
- `Shadow.lean` (module `TurmiteLean.Highways.PlateauSeparation.Shadow`): the two definitions and the finite shadow,
  S1–S10. It imports `TurmiteLean.Parity.ReflectionReturns` and `TurmiteLean.Parity.ReturnDataBridge` and NO
  Highways module (commission section 4: "Keep the helper that proves the shadow separate from the plateau
  geometry."). Add another existing Parity module only if a proof needs it; say which and why.
- `EndStrip.lean` (`…PlateauSeparation.EndStrip`): endpoint parity, Theorem E, the collision margin, the global
  isolation, E0–E8 and I0–I5. Imports `Shadow`, `TurmiteLean.Highways.Plateau.Geometry`,
  `TurmiteLean.Highways.TourStarts`.
- `Infinitude.lean` (`…PlateauSeparation.Infinitude`): N1–N7. Imports `EndStrip`.
`TurmiteLean.lean`, `TurmiteLean/Parity/All.lean`, every existing module, `lakefile.toml`, `lake-manifest.json` and
`lean-toolchain` stay unchanged; no aggregator module (the verifier will build the root
`TurmiteLean.Highways.PlateauSeparation.Infinitude`).

**D2 The fixed statements.** `OPEN/targets_fixed.lean` is the specification. Copy the two definitions into
`Shadow.lean` EXACTLY as written there (add docstrings), and prove every `#check`ed proposition as a theorem under
the name below, with the proposition's hypotheses as arguments in the same order (so that `@name` has exactly the
checked proposition as its type, up to binder names). Write `Parity.blank` where the file does. In the order of the
file:

| # | name | module | commission |
|---|---|---|---|
| Def1 | `labelDifference` (definition) | Shadow | §4 the actual label difference δ |
| Def2 | `returnMask` (definition) | Shadow | §4 its existing changeMask M |
| S1 | `labelDifference_admissible` | Shadow | §4 δ is admissible |
| S2 | `field_eq_toggle` | Shadow | §4 σ_j = toggleOn σ_i M |
| S3 | `returnMask_visitCount_zero` | Shadow | §4 M off the origin-curve cells at i |
| S4 | `returnMask_visitCount_one_zero` | Shadow | §4 M off the origin-curve cells at i+1 |
| S5 | `returnMask_not_companion` | Shadow | §4 M avoids the companion cells of lap i+1 |
| S6 | `returnMask_visitCount_two_zero` | Shadow | §4 M off the origin-curve cells at i+2 (`gammaCell_lap_confined`) |
| S7 | `returnMask_off_origin_curves` | Shadow | §4 the four avoidances in `GammaCell`/`CompanionCell` form |
| S8 | `field_shadow` | Shadow | §4 field relation, k ≤ 3 |
| S9 | `visitCount_shadow` | Shadow | §4 equal visit counts, k ≤ 3 |
| S10 | `visited_shadow` | Shadow | §4 visited-set relation, k ≤ 4 |
| E0 | `same_plateau_visited_eq` | EndStrip | §5 common visitedness from plateau membership |
| E1 | `firstReturn_odd` | EndStrip | §5 |
| E2 | `lastReturn_even` | EndStrip | §5 |
| E3 | `firstReturn_ne_lastReturn` | EndStrip | §5 |
| E4 | `nonempty_proper` | EndStrip | §5 |
| E5 | `end_strip_records_ne` | EndStrip | §5 THE theorem, the commission's statement |
| E6 | `collision_margin` | EndStrip | §5 j + 4 ≤ lastReturn m |
| E7 | `collision_margin_odd` | EndStrip | §5 j ≤ lastReturn m − 5, subtraction and positivity explicit |
| E8 | `collision_margin_exists` | EndStrip | §5 the margin with the rank derived, not given |
| I0 | `equal_visited_mem_plateau` | EndStrip | §6 a competitor with the same visited set lies in the same plateau |
| I1 | `end_strip_isolated` | EndStrip | §6 THE isolation theorem (all odd l) |
| I2 | `last_odd_return_mem` | EndStrip | §6 membership, parity and strip for k = lastReturn m − 1 |
| I3 | `last_odd_return_isolated` | EndStrip | §6 corollary k = lastReturn m − 1 |
| I4 | `third_last_odd_return_mem` | EndStrip | §6 membership, parity and strip for k = lastReturn m − 3 |
| I5 | `third_last_odd_return_isolated` | EndStrip | §6 corollary k = lastReturn m − 3 |
| N1 | `H4_lower` | Infinitude | §7 m ≤ H4 m + 1 from `rank_rises` |
| N2 | `H4_unbounded` | Infinitude | §7 unbounded rank times |
| N3 | `tour_H4_mono` | Infinitude | §7 nondecreasing discovery-tour index |
| N4 | `tour_H4_unbounded` | Infinitude | §7 unbounded discovery-tour index |
| N5 | `tour_H4_strict_increase` | Infinitude | §7 arbitrarily late strict increases |
| N6 | `late_nonempty_plateau` | Infinitude | §7 arbitrarily late nonempty plateaus |
| N7 | `infinitely_many_isolated_odd_returns` | Infinitude | §7 THE infinitude theorem, the commission's form |

Notes on the specification (mine; check them, and tell me if one is wrong):
- E5 is the commission's theorem. Write it with the commission's binder names and order
  (`m i j`, `pos`, `hi`, `hj`, `hij`, `lo`, `up`, `strip`, `hrot`) and its conclusion, with `Parity.blank` for the
  commission's `blank` (the same constant `TurmiteLean.Parity.blank`; the existing Highways modules write it so).
  Its proof follows the commission's route step by step (section 5, "Required proof route"): assume the records
  equal; positivity and common visitedness from plateau membership (E0); `BlankReturnDataEq i j`;
  `q = lastReturn m + 1 − j`, with `1 ≤ q ≤ 4` and `j + q = lastReturn m + 1`; `i + q` in the same plateau; the
  visited-set shadow (S10) at q; the converse plateau correspondence puts `j + q` in the plateau; contradiction.
  No observability premise anywhere.
- The shadow (S1–S10) has NO order hypothesis between i and j (the classification allows i = j). Its only
  hypotheses are the two oddness facts and `BlankReturnDataEq i j`. It must not use, as an assumption, shifted-record
  equality, correctness of external answers, persistence of components, or disjointness from an additional origin
  curve (commission section 4); everything about the mask is DERIVED from the classification: admissibility
  (first conjunct), the field identity (second conjunct), the three zero sets of admissibility through
  `changeMask_visitCount_zero`, `changeMask_visitCount_lap_zero`, `changeMask_not_companion`, and the origin curve
  at i+2 through `gammaCell_lap_confined`.
- The two bounds differ and must stay different: the field relation S8 reaches offset 3; S9 gives equal visit
  counts at offsets ≤ 3; S10 reaches offset 4 because the visited set at offset k+1 is `lapVisited` of the field and
  the visited set at offset k (`visitedIter_succ'`, the definition of `lapVisited`). NO field relation at offset 4
  is stated or used.
- E2 `lastReturn_even` is stated for EVERY m: the hypothesis `0 < m` of the commission's list is not needed for it
  (`discovery_tour_even` is applied at m + 1) and an unused hypothesis would be a linter warning. The stronger
  statement is given; the correspondence table will say so. E1, E3, E4 carry `0 < m`.
- E7 states the odd/even consequence three ways at once: `j + 5 ≤ lastReturn m ∧ 5 ≤ lastReturn m ∧
  j ≤ lastReturn m - 5` (natural subtraction is truncated; the middle conjunct makes the last one meaningful).
- I1 quantifies over ALL odd l, earlier or later than k, with no assumption that l lies in the plateau: that l does
  is derived (I0, from the equality of the visited sets and the plateau correspondence; l is positive because it is
  odd). It claims nothing about even l.
- I3 needs only that the plateau is nonempty (`firstReturn m ≤ lastReturn m`); I5 needs
  `firstReturn m + 3 ≤ lastReturn m` (the index lastReturn m − 3 need not belong to a short plateau).
- N1–N6 derive each transition separately: unbounded rank times (N2) → unbounded discovery-tour index (N4) →
  arbitrarily late strict increases (N5) → arbitrarily late nonempty plateaus (N6) → unbounded isolated odd return
  indices (N7). No "infinitely many nonempty plateaus" or "isolated returns exist" hypothesis anywhere. No
  discovery time, tour index or return is evaluated (N1 uses only `0 ≤ H4 1`, never the value of `H4 1`).
- Out of scope, do not prove or state: `ZeroWorkBound 0`, sharper collision-gap bounds, isolation from even
  returns, any propagation statement of the commission's section 8, determination.
- Helper lemmas are allowed (private or public; report every one with its statement). No helper hypothesis may be
  one of the assumptions the commission's sections 4 and 8 list.

**D3 Documentation in the modules.** Each module opens with a docstring that says: new in the M2 plateau end-strip
milestone of 2026-11-26; what it proves; what it inherits (name the declarations); what stays open. `Shadow.lean`
says why the visited-set relation reaches one offset further than the field relation, and that no field relation at
offset 4 is claimed. `EndStrip.lean` says that the theorem restricts the POSITION of a collision in its plateau and
uses no observability premise, and that the isolation is among odd returns only. `Infinitude.lean` says plainly:
infinitely many isolated odd returns does not mean every odd return is isolated; no density or frequency estimate is
proved; no algorithm for identifying such returns from permitted input is supplied; determination on R remains
neither proved nor refuted. Every public theorem has a docstring in plain words. End each module with
`#print axioms` lines for its public theorems (as the Plateau modules do). Docstrings and comments must not contain
the words `sorry`, `admit`, `axiom` (singular), `native_decide`, `unsafe` or `implemented_by`, nor `#eval` or
`#reduce`: the verifier's source scan rejects them wherever they stand.

## Phase 1 — the correction section, as a DRAFT in scratch (no repository change at all; no lean, no lake)
0. Preflight, read-only: HEAD, branch, `git --no-optional-locks status --porcelain` (expected 18 lines: the author's
   17 untracked entries — `backups/` and sixteen `docs/postrelease_*` — and
   `?? docs/m2_plateau_end_strip_instruction_verbatim.md`), nothing staged; confirm `A` is empty. Log the clock.
1. Read the commission and `OPEN/*` in full. Read `REPO/docs/m2_plateau_separation_audit_report.md` in full
   (148 lines, 34,059 bytes, sha256 `8c759a394ef3e13fb75bc6c06b81de489d5cb76cf68f4dc006c1edc391f89906`; it ends
   with a line feed).
2. Draft the section to be appended, as `A/append_section_v1.md` (commission section 2):
   - It begins with one empty line and a heading that labels it as review corrections appended on 2026-11-26 by
     the M2 plateau end-strip milestone; it says that everything above it is the report as committed in
     `fa03343a…`, unchanged byte for byte (34,059 bytes, the sha256 above), and that the earlier commit is not
     amended.
   - (a) Observability hypotheses. Quote the affected sentence(s) exactly, with the line number in the unchanged
     report (the commission names section 3, line 69). Do what the commission's (a) asks, in its terms: the
     conclusion qualified by the assumed record equality and the derived avoidance of the effective parity domain;
     the observation table made explicitly sequential (which rows presuppose the agreement of which preceding
     fields); the three kinds of statement distinguished — a sufficient condition locating an observable witness, a
     necessary restriction derived under assumed equal records, and a claim that a witness cannot be observable —
     with no claim that the inequality k ≥ i+3 alone proves the last. Do not replace the overstatement by another
     unsupported statement in either direction.
   - (b) Impossibility wording. Quote the sentence of section 5, line 89, exactly; say it is withdrawn; give the
     commission's replacement sentence verbatim; add the commission's two clarifications (equivalence to the
     desired record inequality does not establish impossibility of a future proof; static certified alternatives do
     not settle actual-history reachability) in the commission's sense.
   - For (a) and (b): find EVERY place in the report that makes the corrected claim or depends on it (Summary, body,
     appendix), by a script search and by reading; list each with its line, and say for each whether it is corrected
     by this section or is already qualified. If the same sentences stand in files of
     `docs/m2_plateau_separation_audit_evidence/`, name the files and say that the evidence is not edited.
   - State that neither correction affects the paper proof of Theorem E, and why (which appendix items the proof
     uses, and that none of them uses the two sentences).
   - The Codex review record, accurately: what it did and did not do, in the commission's words (section 2, the
     paragraph beginning "Record the Codex review accurately") and with the fields of `OPEN/codex_review_RESULT.json`
     that say so; that the session and you READ that record (you: the byte copy) and reproduced none of its checks;
     that neither Claude party took part in the review; that the byte copy will stand in this milestone's evidence
     as `docs/m2_plateau_end_strip_evidence/codex_review_RESULT.json`.
   - Do not state as proved in Lean anything that this milestone has not yet proved. One closing sentence may say
     that the milestone which appends the section formalises the shadow, Theorem E, the isolation and the
     infinitude statement, and that its report `docs/m2_plateau_end_strip_report.md` says what was proved.
   - Plain prose in the report's style; no new mathematical claim beyond the two corrections. No count or
     enumeration that claims completeness unless you have checked it as complete (say "found by search" and give
     the search).
   - Quotation tags: a text in backticks or curly quotation marks immediately before `[M2:path:n]` is verbatim from
     line n of the repository file `path` (the unchanged report, the commission's record
     `docs/m2_plateau_end_strip_instruction_verbatim.md`, a Lean source); immediately before `[J:n]` it is verbatim
     from line n of the review's `RESULT.json` (the byte copy). Quotation marks only around the source's own words.
3. Check your draft against the commission line by line and against the report (every quotation by a script: each
   quoted string must occur at the stated line). Output in `A/append_check.txt`.
4. Hand back (Hand-back 1). Do NOT append yet, and do not create any Lean file: I review the draft first against
   my own note, which was written before this brief and which you will be shown afterwards.

## Phase 2 — only after my go-ahead, which will pin the exact bytes to append
1. Append the reviewed section to `REPO/docs/m2_plateau_separation_audit_report.md` by ONE script run that
   (i) checks the report's sha256 is the one above, (ii) appends exactly the pinned bytes, (iii) checks that the
   first 34,059 bytes of the result have that same sha256, and prints the new size and hash. Nothing else in the
   repository changes before this append.
2. Read the modules and statements you need (named files only for `TurmiteLean/Parity`; rule 7). Read the actual
   theorem statements and the directly needed proofs; do not rely on the summaries in the reports or in this brief
   where a repository declaration exists (commission section 3).
3. Create `Shadow.lean`, `EndStrip.lean`, `Infinitude.lean` under `REPO/TurmiteLean/Highways/PlateauSeparation/` and
   prove D2. Compile one process at a time: `nice -n 19 lake build TurmiteLean.Highways.PlateauSeparation.Shadow`,
   then `…EndStrip`, then `…Infinitude`; keep the final successful output of each in `A/build_<Module>.txt`. Record
   every warning verbatim; the final modules compile without warnings. No `set_option` that silences a linter.
4. Conformance, by your own run: `A/conform.lean` imports the root (`…PlateauSeparation.Infinitude`) and contains,
   for every row S1–N7 of D2, `example : <the proposition exactly as in OPEN/targets_fixed.lean> := @<name>`
   (inside the namespace, with the same `open`s), two `rfl` examples that the definitions are the reference forms,
   plus `#check @<name>` and `#print axioms <name>` for every public declaration of the three modules (definitions
   and helpers included). Run `nice -n 19 lake env lean A/conform.lean > A/conform_out.txt`. Allowed: `propext`,
   `Classical.choice`, `Quot.sound` only.
5. Scans by script → `A/scan.txt`: the three modules contain none of the words of D3's last sentence and no
   `set_option`; list every `decide`, `rfl`, `simp`, `omega` call whose goal mentions a numeral index of `lapIter`,
   `visitedIter`, `visitCount`, `T`, `tour`, `H4`, `firstReturn`, `lastReturn` or `area` — there should be none
   beyond offsets added to variables — each with its line and what it proves.
6. State check, read-only: `git --no-optional-locks status --porcelain` (the new
   `TurmiteLean/Highways/PlateauSeparation/` directory as untracked, the report as modified, the verbatim record,
   the author's 17 entries; nothing else), `git diff --stat` (one file, additions only), nothing staged; the first
   34,059 bytes of the report unchanged.

## Later phases (do NOT start them; each needs my go-ahead)
3: an additive verifier stage for the three modules (scripted edit of `scripts/verify_parity.sh`; new files under
`scripts/plateau_separation/`; the two newest evidence directories added to the protected list), refusal rehearsal
on a replica, ONE run of record into `docs/m2_plateau_end_strip_evidence`, byte-identity checks of the Parity,
growth-clock and plateau outputs against `docs/m2_plateau_reduction_evidence` (the files, not their counts), the
theorem correspondence table. C: the focused nanoda audit (run by the session; you run no build while it runs).
4: the documents, read adversarially by you on scratch copies before anything is placed — MATERIAL findings stop a
placement, WORDING findings are recorded and reported. 5: final checks and ONE local commit of explicit paths.

## Hand-back 1 (through your final message; concise)
First line `PHASE 1 COMPLETE: correction section drafted in scratch; no repository change` or `STOPPED: …`. Then:
the draft's path, lines, bytes, sha256; for (a) and (b) the report lines affected (all that you found, with the
search you ran) and one line on what the draft says; any point where the commission's wording left you a choice, and
the choice you made; anything in the commission that this brief gets wrong; any objection to D1 or D2 that you can
already see from reading the statements (do not compile anything to test them); failures, breaches and harness
displays with their clock readings; what you did NOT do.

## Hand-back 2 (after Phase 2)
First line `PHASE 2 COMPLETE: section appended, three modules compiled; nothing staged` or `STOPPED: …`. Then, each
on its own: the append (old and new size and sha256, prefix check); the modules (lines, bytes, sha256); what
compiled, with times and every warning; conformance (how many `example`s, all accepted or which not); the axioms
found; every helper lemma with its statement; every use listed by the scan of step 5; any target not achieved
exactly as fixed, with the precise gap; any design objection; every failure, rerun, breach and harness display
with its clock reading; what you did NOT do.
