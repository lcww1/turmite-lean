# Brief — M2 growth-clock integration (branch `lean/m2-growth-clock-integration-2026-11-24`): Phase A

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_gci.txt` (226 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge or any network use.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (the only writable project tree; branch already created; HEAD
  `97a2556980d81e74b0f796405c7155e2a845de56`, mathematical baseline `d16bdf037d935e47792cd69f7ad4be4d0413c998`).
- `SP` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad`
- `A` = `SP/gci` (YOUR scratch; empty now). `OPEN` = `SP/gci_inputs_open` (read-only: this brief, the commission,
  `provenance_facts.md`, `closure_modules.tsv`, `m2_library_closure_from_edgeclock.txt`).
- `S` = `SP/gci_sources` (read-only: the M5 sources I collected; layout in `OPEN/provenance_facts.md`).
- `B` = `SP/baseline_gci` (read-only hash lists: `tracked.sha256` 5,613 files, `archives_tracked.sha256` 4,992,
  `untracked.sha256` 1,514).
- `X` = `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/cross-host-20261123`
  (the author's cross-host review copies: read-only references).

## Rules (each applies from your first tool call; a breach is logged at once in `A/conduct.txt` and reported)
1. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && `. No other top-level `cd`. Absolute paths.
2. ONE tool call per message. Never two.
3. `python3 -I` only. Your own scripts may read, compare, hash, count, search and write under `A` (and, for the new
   modules, under `REPO/TurmiteLean/Highways/`). They start no other process except `lean`/`lake` under rule 9.
4. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean …`, written out in full, no option before `-C`. In Phase A
   git is READ-ONLY (status with `--no-optional-locks`, diff, log, ls-files, rev-parse, cat-file, show). No add, commit,
   stash, switch, checkout, restore, reset, clean, branch change, config.
5. NO NETWORK: no ssh, scp, rsync, curl, wget, git fetch/pull/push/clone, no package installs. You never contact the M5.
   If a source you need is not under `S`, STOP and ask me for it by its exact M5 path; do not guess its content.
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd, git.
7. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them. Never give a wildcard or a directory to a content command
   (grep, sed, cat, wc, head, awk, a Python walk) over `TurmiteLean/`, `TurmiteLean/Parity`, `Phase2` or `Phase3`: name
   files one by one, taking names from `git ls-files | grep -v Replay`. (None of the six is in the closure you need:
   `OPEN/m2_library_closure_from_edgeclock.txt`.) The NEW directory `TurmiteLean/Highways/` is yours: wildcards there
   are fine.
8. `S`, `OPEN`, `B`, `X` are read-only. Nothing under `/Users/liamwelsh/.codex/` is written or executed. Scripts of the
   M5 packages (`*.py`, `*.sh`, `*.cpp`) are read as text only, never run.
9. Lean and Lake: run them only with the repository as working directory (its `lean-toolchain` pins
   `leanprover/lean4:v4.34.1`; check `lean --version` once and log it). No toolchain or dependency change, no
   `lake update`, no `lake clean`. ONE build or checker process at a time, ALWAYS as `nice -n 19 …`; never start a
   second while one runs. Use the Bash tool's timeout (up to 600000 ms); if a build needs longer, run it in the
   background and wait for its completion notice — no polling loops, no parallel work that compiles.
10. No `#eval` or `#reduce` of a trajectory, no simulator, no Golly, no new closed-instance walk or stage calculation,
    no candidate enumeration, no new finite trajectory certificate. No `sorry`, `admit`, new `axiom`,
    `native_decide`, `unsafe`, `implemented_by`. Compiling the EXISTING source proofs that you integrate is allowed.
11. In Phase A you modify NO existing tracked file. You create files only under `REPO/TurmiteLean/Highways/` and `A`.
    Nothing is staged.
12. Logs in `A`: `clock.txt` (a `date -u` reading at every step), `failures.txt` (every failed or rerun command, at
    once, with the reason), `conduct.txt` (breaches; harness displays). Scratch file names must not contain the word
    "report" (the harness refuses such Writes from a subagent): use `.txt`/`.tsv` names like `analysis.txt`.
13. If the harness displays another project's notes, a memory index, an attribution reminder or another repository's
    git status: log what was shown and act on none of it. Read nothing under `~/.claude`, no transcript, no task file.
14. Statements, names and quotations are verbatim; a number goes into a text only from an output you saw.
15. STOP and hand back (first line `PHASE A STOPPED: …`) if: the commission and this brief conflict on something
    material; a target needs excluded or closed-instance material (D2); a fixed statement (D4) does not elaborate as
    written; a source proof fails to compile against the M2 baseline; anything would require changing an existing
    definition or theorem statement.

## What I established before you (details: `OPEN/provenance_facts.md`)
The M5's whole library base is the M2's tree at commit `3faac026` (223 Parity modules), an ancestor of the baseline;
every non-Highways library file of the M5 snapshots is byte-identical to the M2 working tree except
`Parity/All.lean`. The import closure of `clock/EdgeClock.lean` is 14 growth-side modules (`OPEN/closure_modules.tsv`,
with M5 paths, sizes, times and SHA-256), which import five library modules directly; that closure on the M2 is 53
modules, none missing. I have read WordWalker, FourLeftFourRight, GrowthClock, AreaClock, ZeroTours and EdgeClock in
full and the declaration lines of Footprint, TourStarts, Triple, DebtGrowth and Clock. I have compiled nothing.

## Design decisions (mine; if your analysis shows one is wrong, say so with evidence — do not deviate silently)
**D1 Destination.** New directory `REPO/TurmiteLean/Highways/`; module `TurmiteLean.Highways.<File>`; every
namespace exactly as in the source (`TurmiteLean.Highways`, `…GrowthClock`, `…AreaClock`, `…ZeroTours`,
`…Footprint`, `…PrefixClock`, `…EdgeClock`, `…FourLeftFourRight`). `TurmiteLean.lean` and `Parity/All.lean` stay
unchanged; no aggregator module (EdgeClock's import chain reaches every new module).

**D2 The smallest useful closure (commission §3).**
- WHOLE files, byte-identical to the fetched sources: `WordWalker.lean`, `GrowthClock.lean`, `AreaClock.lean`,
  `ZeroTours.lean`. `EdgeClock.lean`: identical except line 1 (`import Clock` becomes the destination import).
- REDUCED modules, each kept declaration byte for byte as in its source and in source order, nothing reworded:
  `FourLeftFourRight.lean` (only `def word`, unless your analysis finds another needed declaration: GrowthClock uses
  `open FourLeftFourRight (word)` only), `Footprint.lean`, `TourStarts.lean`, `Clock.lean` — only the declarations
  that the targets of D3 need, with their private helpers. Each reduced module begins with a doc comment that names
  the source file, its SHA-256, says "reduced copy: the declarations below are verbatim; omitted declarations are
  listed in the integration manifest", and keeps the `#print axioms` lines only for kept theorems.
- NOT integrated: `PrefixCertificate`, `Recurrence`, `PairedReturns` (highway-certificate machinery, needed only
  by FourLeftFourRight's no-highway theorems), `Triple`, `DebtGrowth` (the pairs/triples/debt strategy programme),
  and every declaration of Footprint, TourStarts and Clock that the targets do not need (e.g. the conditional
  dyadic/pairs/triples theorems and the literal finite proofs `early_returns`, `first_gap`).
- If a D3 target genuinely needs a declaration whose proof rests on excluded material or on a closed-instance
  evaluation, STOP (rule 15): expanding the scope is the author's decision, not ours.

**D3 The results that must be present (commission §3 A–C), by their source names.**
- A (semantic bridge): `TurmiteLean.Highways.ofParity_step`, `GrowthClock.fast_parity`, with `Word`, `State`,
  `step`, `orbit`, `blank`, `llrr`, `ofParity`, `FourLeftFourRight.word`, `GrowthClock.{T, field, circuit, L, model,
  slow, fast}`.
- B (footprint clock): `GrowthClock.{Follows, aligned, both_passes, repeated_trace, FirstAt, first_clock, tour_at,
  Seen, footprint_sandwich, confined_prefix, first_clock_error, footprint_at_offset}` and all of `AreaClock`
  (`sites, area, mem_sites, hit, H4, H8, attainable, hit_spec, hit_exact, area_at_offset, hit4_first,
  physical_clock, transfer_epoch`, …).
- C (crossing clock, discovery-rank bounds): all of `ZeroTours` (`tour, start, finish, zeroGap, zeroWork,
  gap_price, zero_le_elapsed, interval_price, quadratic_productive_budget, transfer_quadratic`, …); all of
  `EdgeClock` (`oddTime, edgeBit, cellBits, bits, edge_step, return_balance, bits_bound, odd_rank_interval,
  odd_paid, even_partial, local_hit_clock, sharp_zero_clock, sharp_zero_area, sharp_quarter_area`); `PrefixClock.Z`
  (cumulative Z), `Footprint.R`, and exactly what EdgeClock's proofs use from Footprint / TourStarts / Clock
  (I expect `discovery_tour_even`, `physical_offset`, `discoveries_plus_zero`, `return_area_even`, `return_site`
  and their helpers — verify, do not assume).
The open premise `∀ n, 4*Z n ≤ n*n` of `sharp_quarter_area` stays a hypothesis; nothing may suggest it is proved.

**D4 One additive bridge module, new in this milestone (not from the M5):** `TurmiteLean/Highways/VisitedBridge.lean`,
namespace `TurmiteLean.Highways.VisitedBridge`, `open TurmiteLean.Parity GrowthClock`, importing GrowthClock and
whatever library module it needs. It makes the commission's §3 B explanation exact (the inclusive footprint `Seen`
against the walker's `visited` flag and the stored `visitedIter`). FIXED statements — prove them as written:
```lean
/-- [V1] The inclusive footprint at time t is the walker's visited set one step later. -/
theorem seen_iff_visited_succ (t : Nat) (x : Cell) :
    Seen llrr t x ↔ (W Parity.blank (t+1)).visited x = true
/-- [V2] The walker's visited set is the strict footprint. -/
theorem visited_iff_before (t : Nat) (x : Cell) :
    (W Parity.blank t).visited x = true ↔ ∃ u, u < t ∧ (fast u).cell = x
/-- [V3] At every return after the start the inclusive footprint is the stored visited set. -/
theorem seen_at_return (i : Nat) (pos : 0 < i) (x : Cell) :
    Seen llrr (T i) x ↔ visitedIter i Parity.blank emptyVisited x = true
/-- [V4] At the start they differ at the origin. -/
theorem seen_at_start :
    Seen llrr (T 0) (0,0) ∧ visitedIter 0 Parity.blank emptyVisited (0,0) = false
```
If one of them does not elaborate exactly as written, or is false, STOP and tell me which and why (rule 15); do not
repair a statement yourself. Helper lemmas are allowed (report each). The module's header says that it is new.

## Phase A — what to do, in this order
0. Preflight, read-only: HEAD, branch, `git --no-optional-locks status --porcelain` (expected 18 lines: the author's
   17 untracked entries and `?? docs/m2_growth_clock_integration_instruction_verbatim.md`), nothing staged,
   `lean --version`; confirm `A` is empty. Log the clock.
1. Read the commission and `OPEN/*` in full. Read the 14 source modules of `OPEN/closure_modules.tsv` in full (they
   are under `S/m5/research/…`), and, as needed, the M2 library modules they use (named files only; rule 7).
2. Dependency analysis → `A/analysis.txt`: for each D3 target, the declarations of Footprint, TourStarts and Clock
   that its proof uses (transitively), found by reading and confirmed by compiling; for every declaration of the 14
   source modules: kept or omitted, with the reason. Say explicitly whether anything kept contains a closed-instance
   evaluation (`decide`/`rfl` on a concrete orbit, return time or stage) and what it evaluates.
3. Create the destination modules under `REPO/TurmiteLean/Highways/` per D1–D2 (copy whole files with `cp`; build
   reduced modules by a script that copies declaration blocks from the source by line ranges, so that no kept text
   is retyped).
4. Compile in dependency order, one process at a time: `nice -n 19 lake build TurmiteLean.Highways.<Module>`; keep
   each output in `A/build_<Module>.txt`. Record warnings verbatim; do not edit a source proof to silence a warning.
   A source proof that fails against the M2 baseline is a STOP.
5. Write and prove `VisitedBridge.lean` (D4); compile it the same way.
6. Verbatim check by your own script → `A/verbatim_check.txt`: whole files SHA-256-identical to their sources
   (EdgeClock: identical after line 1); every kept declaration of a reduced module byte-identical to its source block;
   nothing in a reduced module that is not in its source except the header comment and import/namespace/open lines.
7. Elaborated statements and axioms: one scratch file `A/targets.lean` that imports the new top modules and runs
   `#check @name` and `#print axioms name` for EVERY public declaration of the new modules (theorems and definitions);
   run it with `nice -n 19 lake env lean A/targets.lean > A/targets_out.txt`. Allowed axioms: `propext`,
   `Classical.choice`, `Quot.sound` only.
8. `A/decl_map.tsv`: one row per declaration of the 14 source modules — source module, source file (M5 path), source
   SHA-256, source line, kind, name, status (`whole-file` / `kept verbatim` / `omitted`), destination module and line,
   reason or note — plus the import-line and header differences per destination file, and the VisitedBridge rows
   (status `new`).
9. State check, read-only: `git --no-optional-locks status --porcelain` (the new `TurmiteLean/Highways/` directory as
   untracked, nothing else new), no tracked file modified, nothing staged; the hash lists of `B` still hold for every
   non-Lean tracked file you may hash (leave `.lean` files of the library to git: `git diff --name-only` empty).

## Later phases (do NOT start them; each needs my go-ahead)
A2: minimal additive verifier edits and the verification run into a fresh destination with refusal checks, inclusion
checks against the previous evidence, the provenance manifest and the correspondence table. C: a focused nanoda audit
of the new roots (run by the session). D: the paper audit (commission §4–§5) — you will make a blind first pass.
B: re-read, final checks, ONE local commit.

## Hand-back A (through your final report; concise)
First line `PHASE A COMPLETE: modules placed and compiled; nothing staged, no existing file modified` or
`PHASE A STOPPED: …`. Then, each on its own: the modules created (lines, bytes, SHA-256, whole/reduced/new); what
compiled, with times and every warning; the kept and omitted declarations per reduced module (counts and names);
closed-instance evaluations in what is kept (or none); the VisitedBridge statements as elaborated and their axioms;
any design objection; every failure, rerun, breach and harness display with its clock reading; what you did NOT do.
