# M2 growth-clock integration — report

Branch `lean/m2-growth-clock-integration-2026-11-24`, from `97a2556980d81e74b0f796405c7155e2a845de56` (mathematical
baseline `d16bdf037d935e47792cd69f7ad4be4d0413c998`). Commission: `docs/m2_growth_clock_integration_instruction_verbatim.md`.
Evidence: `docs/m2_growth_clock_integration_evidence/` (paths below are relative to it). Process, parties, failures
and reruns: `docs/m2_growth_clock_integration_completion_record.md`.

Notation: `fast t = orbit llrr t` is the four-colour (LLRR) word walker and `slow t = orbit word t` the eight-colour
(LLLLRRRR) one; `T i` is the `i`-th return time of the library's blank parity walker (`T 0 = 0`,
`T (i+1) = T i + L i`, `L i` the length of lap `i`); `area w t` counts the cells occupied at times `0, …, t`; `H4 m`,
`H8 m` are the first times at which the area of the four-, eight-colour walker reaches `m`.

## 1. What now compiles against the M2 baseline

Nine new modules under `TurmiteLean/Highways/` (1,295 lines), compiled by the pinned Lean 4.34.1 with no warning:

| module | lines | origin |
|---|---|---|
| `WordWalker` | 72 | M5 file, byte-identical |
| `FourLeftFourRight` | 18 | M5 file reduced to the definition `word` |
| `GrowthClock` | 269 | M5 file, byte-identical |
| `AreaClock` | 193 | M5 file, byte-identical |
| `ZeroTours` | 163 | M5 file, byte-identical |
| `TourStarts` | 88 | M5 file reduced to 5 of its 15 declarations |
| `Clock` | 35 | M5 file reduced to 2 of its 25 declarations |
| `EdgeClock` | 382 | M5 file, identical except its import line |
| `VisitedBridge` | 75 | new in this milestone |

- Their import closure is 60 modules: the nine and 51 library modules, every one of the 51 byte-identical to the
  M5's library snapshot (`closure_library_hashes.tsv`). No existing module, definition or theorem statement was
  changed; `TurmiteLean.lean` and `Parity/All.lean` are untouched; the two roots (`EdgeClock`, `VisitedBridge`)
  import together with `TurmiteLean.Parity.All` without a name clash (`orchestrator_checks/joint_import_out.txt`).
- Of the 307 declarations in the 14 M5 modules of `EdgeClock`'s import chain, 112 are here and 195 are not: the
  highway-certificate modules (`PrefixCertificate`, `Recurrence`, `PairedReturns`), `Footprint`, `Triple`,
  `DebtGrowth`, and the parts of `FourLeftFourRight`, `TourStarts` and `Clock` that the commissioned results do not
  need — among them every literal trajectory proof of that chain (`declaration_map.tsv`,
  `INTEGRATION_MANIFEST.md` §6). Nothing that is kept evaluates the trajectory beyond its initial state.
- The only tracked file modified is `scripts/verify_parity.sh` (44 lines added, 6 removed — the removed ones are
  comment lines that were re-wrapped or reworded and the closing line of a list): two more protected archives
  (74 now) and a growth-clock stage. New: `scripts/highways/` (kernel audit by defining
  module, statement generator, generated statements).

## 2. The unconditional growth results imported

Full elaborated statements, source lines and term status: `theorem_correspondence.md`. All of the following are
proved; each uses no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

**A. Semantic bridge** (`WordWalker`, `GrowthClock`).
`ofParity_step : ofParity (Parity.step s) = step llrr (ofParity s)` and
`fast_parity : fast t = ofParity (W Parity.blank t)`: the word walker run on `llrr` from the blank state IS the
library's blank parity walker, step for step. Conventions, unchanged: turn by the rotor of the symbol read, write
that symbol plus one (modulo the word length) into the cell being left, move; blank start at the origin heading
north; one step per unit of time; returns and laps indexed as in the library. No second LLRR semantics exists: the
only walker added is the M5's, and these two theorems are its proved correspondence.

**B. Footprint clock** (`GrowthClock`, `AreaClock`).
- `footprint_at_offset`: for `k ≤ 2 * L i`, `Seen word (2 * T i + k) x ↔ Seen llrr (T i + min k (L i)) x` — the
  commission's `V8(2*T_i + k) = V4(T_i + min(k, L_i))`. With it: `both_passes`, `repeated_trace` (the eight-colour
  walker traces lap `i` twice), `area_at_offset` (the same law for areas), `first_clock` (a first arrival at
  `T i + n` in the four-colour walk is a first arrival at `2 * T i + n` in the eight-colour walk),
  `first_clock_error`, `footprint_sandwich` (`Seen llrr (s/2) x → Seen word s x` and `Seen word s x → Seen llrr s x`),
  `physical_clock` (`H4 m = T i + n ∧ n < L i ∧ H8 m = 2 * T i + n ∧ n ≤ 2 * (m − 1)` for some `i, n`),
  `transfer_epoch`, and the one unconditional time bound in sight, `confined_prefix` (exponential in the carrier).
- **Visited-set convention.** `Seen w t x := ∃ u, u ≤ t ∧ (orbit w u).cell = x` is INCLUSIVE of the present cell;
  `sites`, `area`, `H4`, `H8` use it. The library walker's `visited` flag is the STRICT past. The new module states
  the relation exactly: `Seen llrr t x ↔ (W blank (t+1)).visited x = true` [V1];
  `(W blank t).visited x = true ↔ ∃ u, u < t ∧ (fast u).cell = x` [V2]; at a return after the start,
  `0 < i → (Seen llrr (T i) x ↔ visitedIter i blank emptyVisited x = true)` [V3]; at the start they differ at the
  origin, `Seen llrr (T 0) (0,0) ∧ visitedIter 0 blank emptyVisited (0,0) = false` [V4]. Nowhere are the two
  notions identified at different times.

**C. Crossing clock and discovery-rank bounds** (`ZeroTours`, `TourStarts`, `Clock`, `EdgeClock`).
- Definitions kept as on the M5: `oddTime i` (total length of the odd-indexed laps before return `i`);
  `edgeBit i p` (parity of the walker's crossing counter of half-edge `p` at return `i`), `cellBits`, `bits D i`
  (their sum over a carrier list `D`); `tour t`, `start t`, `finish t` (the lap containing time `t`);
  `zeroGap m := start (H4 (m+1)) − finish (H4 m)` (the time from the end of the lap of the `m`-th discovery to the
  start of the lap of the next one; natural subtraction, so `0` when there is no lap between them); `zeroWork a k` (sum of `zeroGap` over ranks `a, …, a+k−1`); cumulative `Z n := zeroWork 1 n`.
- Exact return balance, with its carrier assumptions: `return_balance : D.Nodup → (∀ t < T i, (fast t).cell ∈ D) →
  T i = 2 * oddTime i + bits D i`, and `bits_bound : bits D i ≤ 2 * D.length` (two edge representatives per
  carrier cell). `discovery_tour_even`: every discovery lies in an even-indexed lap.
- `local_hit_clock` (for `0 < a`, `b = a + k`): `zeroWork a k ≤ H4 b − H4 a ≤ 2 * zeroWork a k + 2 * (b − 1)` and
  `2 * zeroWork a k ≤ H8 b − H8 a ≤ 4 * zeroWork a k + 4 * (b − 1)`.
- `sharp_zero_clock`, for every `n`: `Z n + n ≤ H4 (n+1) ≤ 2 * Z n + 2 * n` and
  `2 * Z n + n ≤ H8 (n+1) ≤ 4 * Z n + 4 * n`. `sharp_zero_area`: at every time `t`, `t < 2 * Z n + 2 * n` with
  `n = area llrr t`, and `t < 4 * Z n + 4 * n` with `n = area word t`.
- **Conditional, premise OPEN:** `sharp_quarter_area : (∀ n, 4 * Z n ≤ n * n) → ∀ t, 2 * t < n * n + 4 * n` (four
  colours) `∧ t < n * n + 4 * n` (eight colours), `n` the respective area at time `t`; and `transfer_quadratic`
  (`zeroWork m m ≤ K * (m * m)` gives quadratic bounds on `H4 (2m) − H4 m` and `H8 (2m) − H8 m`). Their premises
  are open dynamical bounds; importing the clock proves neither.

**The same theorems as on the M5?** Three layers, each named for what it is (`INTEGRATION_MANIFEST.md` §7): the
source text of every kept declaration is byte-identical; no omitted declaration, instance, notation or attribute
can change how the kept text elaborates; and the M5's own compiled modules, read as data, agree constant by
constant with the M2 build — 413 shared constants, kind, type and value equal for all, every public statement the
same kernel term (`term_correspondence/`). That comparison re-checks no proof.

## 5. Verification, preservation and limits

- **Repository verifier** (`scripts/verify_parity.sh`, run of record `verify_parity_output.txt`): PASS. 235 Parity
  and 9 growth-clock modules compiled; the Parity signatures (6,602) and kernel records (11,354) are byte-identical
  to those of the previous milestone, and all 548 baseline signatures and 1,198 kernel records are preserved; the
  growth clock adds 88 signatures and 419 kernel records (by defining module, private constants included; four of
  them are on-demand auxiliary lemmas of library definitions and carry `TurmiteLean.Parity` names). Run 1 failed
  on a name pattern of the brief that was too narrow for those four; its outputs equal run 2's (`verifier_runs.txt`).
  Refusal rehearsal on a replica: 93 of 93 cases as expected.
- **Focused nanoda audit** (`nanoda/README.md`), a fresh build of the 60-module closure exported by the reviewed
  lean4export and checked by the reviewed nanoda binary under the reviewed policy: `Checked 3766 declarations with
  no errors` — the 417 safe constants of the new modules with their complete dependencies; read-back matched all
  3,766; four controls behaved as required. Not checked: two compiler-generated `._unsafe_rec` helpers; executable
  behaviour. It was run by the orchestrating session, not by an independent party. The audit of `d16bdf03` by a
  Codex session is inherited, not rerun, and does not cover these modules.
- **Preservation.** Against the hash lists taken before any work: the 5,613 tracked files are unchanged except
  `scripts/verify_parity.sh`; the 4,992 tracked files of the 97 evidence and archive directories are unchanged;
  the author's 1,514 untracked files are unchanged; `Turmites` and `vant-hunts` were not touched; toolchain and
  dependencies are unchanged. On the M5 nothing was written and no job was started
  (`provenance/remote_commands.txt`).
- **Limits.** The M5 build itself was not kernel-checked on the M2; only its sources were recompiled here. The
  sparse-scale, debt, credit-carry and dyadic machinery of the M5 is not integrated: it was read for the paper
  audit only. No stage evaluation, trajectory search, simulation or empirical run was made.
