# M2 growth-clock integration — report

Branch `lean/m2-growth-clock-integration-2026-11-24`, from `97a2556980d81e74b0f796405c7155e2a845de56` (mathematical
baseline `d16bdf037d935e47792cd69f7ad4be4d0413c998`). Commission: `docs/m2_growth_clock_integration_instruction_verbatim.md`.
Evidence: `docs/m2_growth_clock_integration_evidence/` (paths below are relative to it). Process, parties, failures
and reruns: `docs/m2_growth_clock_integration_completion_record.md`. Sections 1, 2 and 5 were drafted by the
orchestrating session (Claude Fable 5.2) and checked by the subagent (Claude Opus 5.5); sections 3 and 4 are the
subagent's paper audit after reconciliation with the session's sealed notes.

Notation: `fast t = orbit llrr t` is the four-colour (LLRR) word walker and `slow t = orbit word t` the eight-colour
(LLLLRRRR) one; `T i` is the `i`-th return time of the library's blank parity walker (`T 0 = 0`,
`T (i+1) = T i + L i`, `L i` the length of lap `i`); `area w t` counts the cells occupied at times `0, …, t`; `H4 m`,
`H8 m` are the first times at which the area of the four-, eight-colour walker reaches `m`.

## Summary

1. **What compiles.** Nine new modules under `TurmiteLean/Highways` (1,295 lines: four M5 files byte-identical, one
   identical except its import line, three reduced, one new) compile against the M2 baseline with the pinned Lean
   4.34.1. No existing module, definition or theorem statement was changed. Repository verifier: PASS. Focused
   nanoda audit: 3,766 declarations checked, no errors.
2. **Imported, unconditional.** The bridge `fast_parity` (the M5 word walker on `llrr` is the library's blank
   parity walker, step for step); the footprint clock `V8(2*T_i + k) = V4(T_i + min(k, L_i))` for `0 ≤ k ≤ 2*L_i`,
   with first arrivals and the footprint sandwich; the exact return balance `T i = 2*oddTime i + bits D i` with at
   most two edge bits per carrier cell; `local_hit_clock`; and for every `n`
   `Z n + n ≤ H4 (n+1) ≤ 2*Z n + 2*n` and `2*Z n + n ≤ H8 (n+1) ≤ 4*Z n + 4*n`. The quadratic time-versus-area
   bound is imported as a CONDITIONAL theorem; its premise `∀ n, 4*Z n ≤ n*n` is open.
3. **Weakest missing dynamical statement.** (EV): there are `C` and `q` such that any two returns of the blank
   LLRR history with the same stored visited set of `m` cells are at most `C·m^q` steps apart — a polynomial
   strengthening of the M2 library's exponential `equal_visited_returns_duration_lt`, equivalent on paper to a
   power-law lower bound on the footprint. No next theorem with dynamical content weaker than the conclusion was
   found. The joint-dyadic route reaches cofinal common cuts only under an open premise, needs a second open
   premise (the room) to go beyond them, and even then ends on the tour-index axis. Recommended next theorem: the
   formal "plateau reduction", which has no new dynamical content (section 3.5).
4. **Determination on R.** Nothing here decides it, in either direction. The M5 collision is a collision in a
   smaller observation type; on paper (from the M5's frozen-rotor lemma and its report's statement that the two
   tours differ) its two tours have different rotor fields; it says nothing about `BlankReturnDataEq`. A bridge
   of objects, on paper: every `BlankReturnDataEq` pair lies inside one zero gap of the growth clock.
   Determination asks whether the permitted data are injective along such a run, growth whether the run is
   polynomially short; neither implies the other (section 4).
5. **Verification and limits** (section 5). The nanoda audit was run by the orchestrating session, not by an
   independent party; two compiler-generated helpers are outside it; the M5 build was compared with the M2 build as
   data, not re-checked; every paper inference of sections 3 and 4 is unchecked by Lean.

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
  changed; `TurmiteLean.lean` and `TurmiteLean/Parity/All.lean` are untouched; the two roots (`EdgeClock`, `VisitedBridge`)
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
  `transfer_epoch`, and `confined_prefix`, an unconditional but exponential bound of time by the size of a
  confining carrier (eight-colour walker).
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

## 3. Paper audit: the next growth proof obligation

Phase D, pass 2, written from 00:53:59 UTC on 2026-11-25 by the Opus 5.5 subagent; paper only (no Lean, `lake`, evaluation or script run on any source). It condenses the frozen pass-1 audit, `paper_audit/paper_audit_pass1_blind.md` in the evidence directory (sha256 d031870b…), which keeps the full 62-row classification and the longer arguments, and adds the results of the reconciliation with the sealed notes of the orchestrating session (called the coordinator below; its notes and the reconciliation note are in `paper_audit/` too). Tags as in pass 1: `[M5:p:n]` is line n of the fetched copy of `/Volumes/TurmiteData/Research/p`, `[M2:p:n]` line n of `p` in the M2 working tree, `[CM:commission_gci.txt:n]` the commission (its line n is line n+6 of `docs/m2_growth_clock_integration_instruction_verbatim.md`); a backticked text immediately before a tag is verbatim from that line. *Paper inference (mine)* marks a deduction of the subagent; *paper inference (coordinator's, checked here)* one proposed in the coordinator's brief and tested in this pass. Nothing so marked has been checked by Lean. Notation: A(t) the inclusive four-colour footprint; V_i the stored visited set at return i; the m-th zero gap is the closed interval [finish(H4 m), start(H4(m+1))].

### 3.1 Classification (condensed; the full table is in the pass-1 file)

| # | Result | Class | Where | Decisive text |
|---|---|---|---|---|
| 1 | Footprint clock, cellwise and in area | unconditional theorem | integrated | `Seen word (2*T i+k) x ↔ Seen llrr (T i + min k (L i)) x` [M2:TurmiteLean/Highways/GrowthClock.lean:244]; `area word (2*T i+k)=area llrr (T i+min k (L i))` [M2:TurmiteLean/Highways/AreaClock.lean:105] |
| 2 | Return balance; two edge bits per cell | unconditional theorem | integrated | `T i = 2*oddTime i+bits D i` [M2:TurmiteLean/Highways/EdgeClock.lean:119]; `bits D i≤2*D.length` [M2:TurmiteLean/Highways/EdgeClock.lean:135] |
| 3 | Sharp zero clock (rank, interval and time forms) | unconditional theorem | integrated | `Z n+n≤H4 (n+1) ∧ H4 (n+1)≤2*Z n+2*n ∧` [M2:TurmiteLean/Highways/EdgeClock.lean:341]; `(let n := area llrr t; t<2*Z n+2*n) ∧` [M2:TurmiteLean/Highways/EdgeClock.lean:355] |
| 4 | Zero gaps flat; Z the sum of gaps; discoveries only in even tours | unconditional theorem | integrated | `(lo : finish (H4 m) ≤ t) (hi : t ≤ start (H4 (m+1))) : area llrr t=m := by` [M2:TurmiteLean/Highways/ZeroTours.lean:95]; `tour (H4 j)%2=0` [M2:TurmiteLean/Highways/TourStarts.lean:43] |
| 5 | Inclusive footprint against stored visitedness | unconditional theorem | integrated (new module) | `Seen llrr (T i) x ↔ visitedIter i Parity.blank emptyVisited x = true := by` [M2:TurmiteLean/Highways/VisitedBridge.lean:47] |
| 6 | Confined eight-colour prefix: exponential | unconditional theorem | integrated | `s < 4*carrier.length*4^carrier.length := by` [M2:TurmiteLean/Highways/GrowthClock.lean:202] |
| 7 | Equal visited sets: exponential duration; collision pairs on the corner-excluded carrier | unconditional theorem | M2 library (baseline) | `returnTime blank blank_blockAligned.finiteRotorSupport i < 2 * L.length * 4 ^ L.length := by` [M2:TurmiteLean/Parity/EqualVisitedDuration.lean:68]; `TurmiteLean.Parity.corner_excluded_duration_of_blankReturnDataEq : ∀ (i j : Nat),` [M2:docs/m6_stage13_reachability_exclusion_evidence/theorem_statements.txt:18729] |
| 8 | Equivalences: quadratic Z and square-root area (both walkers); sparse scales; sponsored work | unconditional theorem | M5-only | `(∃ B, ∀ n, Z n≤B*(n*n)) ↔` [M5:LLRR-growth-strategies-20261121/clock/Clock.lean:361]; `UpperTime w M p q ↔ UpperWork M b p q := by` [M5:LLRR-growth-strategies-20261121/scales/ZeroScale.lean:36]; `(∃ C, ∀ n, Z n≤C*(n*n)) ↔ (∃ C, ∀ N, sponsoredZero N≤C*(mass N*mass N)) := by` [M5:LLRR-credit-carry-20261121/proof/ApexCarry.lean:570] |
| 9 | Credit carry: discovery supply; root tours paid | unconditional theorem | M5-only | `contourCredit N≤2*mass N*(mass N-1)` [M5:LLRR-credit-carry-20261121/proof/ApexCarry.lean:453]; `((rootTours N).map L).sum≤2*(area llrr (T N)*area llrr (T N)) := by` [M5:LLRR-credit-carry-20261121/proof/ApexCarry.lean:436] |
| 10 | Tour ceiling (private) and area–tail inequality | unconditional theorem | M5-only | `L i≤2*area llrr (T N)` [M5:LLRR-credit-carry-20261121/proof/ApexCarry.lean:347]; `(mass N).sqrt≤2*(P/4+tail P N)+1` [M5:LLRR-fixed-band-20261121/proof/BandEscape.lean:55] |
| 11 | Tiers, largest threshold, tier one at dyadic cuts, cofinal-budget equivalence | unconditional theorem | M5-only | `threshold (tiers n)≤4*(n.log2+2)^2` [M5:LLRR-log-charge-20261121/proof/MovingTiers.lean:95]; `(∃ C, ∀ a, ∃ k, a≤k ∧ suffixAt C (2^k)) := by` [M5:LLRR-moving-tail-20261122/bounds/DyadicCuts.lean:60] |
| 12 | Four-age brackets sound and nested; failures at most uncertified; rotors frozen in a lap | unconditional theorem | M5-only | `value true i s d c ≤ cell true 4 i s d c := by` [M5:LLRR-joint-dyadic-37/proof/FourAge.lean:103]; `rotorOf ((model i n).symbols (model i n).cell)=rotorOf (field i (model i n).cell) := by` [M5:LLRR-dyadic-suffix-20261122/proof/RotorProbes.lean:20] |
| 13 | Quadratic time–area bounds | conditional; premise 4Z(n) ≤ n² for all n | integrated | `theorem sharp_quarter_area (paid : ∀ n, 4*Z n≤n*n) (t : Nat) :` [M2:TurmiteLean/Highways/EdgeClock.lean:366] |
| 14 | One doubling of the rank clock | conditional; premise at one m | integrated | `(zeroBudget : zeroWork m m ≤ K*(m*m)) :` [M2:TurmiteLean/Highways/ZeroTours.lean:155] |
| 15 | Credit-carry payments | conditional; premises at all N or n | M5-only | `theorem from_sponsored (C : Nat) (paid : ∀ N, sponsoredZero N≤C*(mass N*mass N))` [M5:LLRR-credit-carry-20261121/proof/ApexCarry.lean:544] |
| 16 | Premises at every scale: dyadic signed growth; first-hit envelope | conditional; premise at every k or n | M5-only | `(h : ∀ k : Nat, let j := 2^k-1; Z j≤12*S j+K*j) (t : Nat) :` [M5:LLRR-growth-strategies-20261121/clock/Clock.lean:268]; `(envelope : ∀ n : Nat, hit w (M*b^n)≤C*B^n) :` [M5:LLRR-growth-strategies-20261121/scales/ScaleGrowth.lean:36] |
| 17 | Second moment | conditional; premise 0 ≤ S, 0 < Q | M5-only | `AnchorBands.uncertain 0 J a n * Q ≤ (n:Int)*Q-S*S := by` [M5:LLRR-joint-dyadic-37/proof/MomentCount.lean:106] |
| 18 | Concentration, band frequency or margin products give cofinal common cuts | conditional; premises at arbitrarily late bands | M5-only | `0≤S ∧ 0<Q ∧ (n:Int)*Q-S*S<((n/(h+2):Nat):Int)*Q) :` [M5:LLRR-joint-dyadic-37/proof/MomentCount.lean:128]; `(bad : failures (h+2) (2^h) (2^h) < ((2^h/(h+2):Nat):Int)) :` [M5:LLRR-joint-dyadic-35/bounds/ExponentBands.lean:31] |
| 19 | A common cut pays the gate and the signed part | conditional; premise `strong k` | M5-only | `DyadicMoment.gate k ∧ ∀ b, b+3≤tiers (2^(k+2)) →` [M5:LLRR-joint-dyadic-35/proof/CommonCut.lean:119] |
| 20 | Room and bias give a tier's suffix test; cofinal gate and `upper` give cofinal suffix and budget tests; durations give `upper` | conditional | M5-only | `(room : let a:=N/2^j; 5*(2:Int)^j*ceiling r z s a (N-a) ≤ 6*(2:Int)^r*N)` [M5:LLRR-dyadic-suffix-20261122/bounds/LivingHeight.lean:117]; `(occurs : ∀ e, ∃ k, e≤k ∧ gate k ∧ ∀ b, b+3≤tiers (2^(k+2)) → upper (2^(k+2)) b) :` [M5:LLRR-dyadic-suffix-20261122/bounds/DyadicMoment.lean:41]; `DyadicMoment.upper N b := by` [M5:LLRR-joint-dyadic-34/proof/DurationBounds.lean:83] |
| 21 | Cofinal budgets give cofinal log charge, a tight cut and small area along it; previous power | conditional | M5-only | `∀ a, ∃ n, a≤n ∧ work logPrice n≤(2*B)*n := by` [M5:LLRR-log-charge-20261121/proof/MovingTiers.lean:126]; `∃ cut : Nat → Nat, (∀ j, cut j<cut (j+1)) ∧ Cofinal cut ∧ Tight cut := by` [M5:LLRR-tour-tightness-20261121/envelope/CheapCuts.lean:11]; `BudgetAt (2*B) (2^n.log2) := by` [M5:LLRR-moving-tail-20261122/bounds/DyadicCuts.lean:44] |
| 22 | Four-age collision, tours 2,023 and 10,057 | literal finite proof (compact modules not fetched) | M5-only statement | `theorem no_exact_decoder : ¬∃ f : View→Int, ∀ i, f (actual i)=R i 1 := by` [M5:LLRR-joint-dyadic-37/proof/Collision.lean:18]; `lo shared ≤ -12 ∧ 12≤hi shared ∧ 24≤hi shared-lo shared := by` [M5:LLRR-joint-dyadic-37/proof/Collision.lean:28] |
| 23 | Early cuts, bands, annuli and room from blank | literal finite proof | report-only | `The strong low-unmatched condition fails at returns 1,024 and 2,048.` [M5:LLRR-joint-dyadic-35/proof/REPORT.md:3]; `These statements have no external measurement premise.` [M5:LLRR-joint-dyadic-37/proof/REPORT.md:15] |
| 24 | 4Z(n) ≤ n² through n = 188,724,199; the 7/4 analogue | arithmetic certificate; premises: archive areas | M5-only (7/4: report-only) | `theorem archivedRange (observed : 188724200≤area llrr 40000000000000)` [M5:LLRR-growth-strategies-20261121/scales/ZeroScale.lean:125]; `Lean checks the extension using the measured prefix and these three checkpoint area lower bounds as explicit premises.` [M5:LLRR-credit-carry-20261121/REPORT.md:38] |
| 25 | `strong` at 2³⁵, 2³⁶, 2³⁷; band-4 and exponents 32–36 failure counts | arithmetic certificate; premise `agrees` | M5-only | `theorem physical_if_agrees (m : agrees 35 covered full) : strong 35 := by` [M5:LLRR-joint-dyadic-37/bounds/Cut37.lean:71]; `theorem physical_bound (obs : ∀ p, 32≤p → p<32+5 → agrees 7 p gate row) : failures 7 32 5≤0 := by` [M5:LLRR-joint-dyadic-37/bounds/FiveAnnuli.lean:41] |
| 26 | Log charge below one to 1.008T; long tours carry the time near 40T; band-4 variance; room fails at 16,384 | empirical observation | report-only | `The 616 tours above the million-step threshold occupied 2,409,990,608 of the 3,997,494,748 elapsed steps between these returns.` [M5:LLRR-tour-tightness-20261121/REPORT.md:20]; `A physical replay finds that the original 6/5 room fails at return 16,384.` [M5:LLRR-joint-dyadic-34/proof/REPORT.md:3] |
| 27 | Z(n) = O(n²); any finite exponent | open dynamical assertion | — | `The all-time statement \(Z(n)=O(n^2)\) remains open.` [M5:LLRR-credit-carry-20261121/REPORT.md:3]; `The infinite-time exponent remains open.` [M5:LLRR-growth-strategies-20261121/REPORT.md:5] |
| 28 | Sponsored work paid from deposits | open dynamical assertion | — | `A sufficient next result would bound the unpaid length of sponsored zero-gain tours by a fixed multiple of deposits already earned from discoveries.` [M5:LLRR-credit-carry-20261121/REPORT.md:44] |
| 29 | Band frequency or concentration at late bands; room on late common cuts; cofinal tightness | open dynamical assertion | — | `A dynamical estimate for that cofinal premise remains open.` [M5:LLRR-joint-dyadic-37/proof/REPORT.md:49]; `The false all-cuts room assertion cannot supply the induction.` [M5:LLRR-joint-dyadic-34/proof/REPORT.md:50]; `**Tour-length tightness along a cofinal sequence remains open.**` [M5:LLRR-tour-tightness-20261121/REPORT.md:5] |
| 30 | A growth law | open dynamical assertion | — | `A growth law for LLRR and its transfer to LLLLRRRR remain open.` [M5:LLRR-joint-dyadic-36/REPORT.md:58] |

### 3.2 Route A: a uniform bound on Z

*What the clock gives.* Row 3 makes n + Z(n) the first-hit clock up to a factor 2. Paper inference (mine): "Z(n) ≤ B·n^p for all n" is therefore equivalent to "t ≤ C·A(t)^p for all t ≥ 1" — not a weaker sufficient condition. The M5 proves the case p = 2 for both walkers (row 8).

*Conditional and measured.* Row 13 needs 4Z(n) ≤ n² at every n; row 14 needs a budget at one rank and bounds one doubling, so a budget at every dyadic rank gives an all-time bound by monotonicity of the rank clock (paper inference, mine). Row 24 certifies 4Z(n) ≤ n² up to n = 188,724,199 under archive premises; `The finite prefix supplies no bound for future $n$.` [M5:LLRR-growth-strategies-20261121/clock/REPORT.md:62]

*Credit carry.* Row 8 reduces the quadratic case to zero-gain tours with a historical sponsor, and row 9 proves the supply side. The package's next target (row 28) is stronger than a polynomial bound needs (it forces exponent 2), and the package records why it is hard: `The proof gives no uniform bound on descendant work in terms of the area at the root.` [M5:LLRR-credit-carry-20261121/proof/REPORT.md:13]

*The unconditional baseline is kernel-checked up to short paper steps.* Two statements bound confinement exponentially: the integrated prefix bound, `(confined : ∀ u, u≤s → (slow u).cell ∈ carrier) :` [M2:TurmiteLean/Highways/GrowthClock.lean:201] (row 6), and the library's `theorem equal_visited_returns_duration_lt : ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →` [M2:TurmiteLean/Parity/EqualVisitedDuration.lean:65] (row 7). Paper steps (coordinator's, checked here):
1. The gap's endpoints are returns. With `noncomputable abbrev finish (t : Nat) := T (tour t)+L (tour t)` [M2:TurmiteLean/Highways/ZeroTours.lean:9], `noncomputable abbrev L (i : Nat) := (circuit i).length` [M2:TurmiteLean/Highways/GrowthClock.lean:14] and `TurmiteLean.Parity.returnTime σ₀ hs i + (TurmiteLean.Parity.stageLap σ₀ hs i).length` [M2:docs/m6_stage13_reachability_exclusion_evidence/theorem_statements.txt:37324], finish(H4 m) = T_a with a = tour(H4 m) + 1 ≥ 1, and start(H4(m+1)) = T_b with b = tour(H4(m+1)).
2. One footprint. The area is m on the whole closed interval, `including both of its north-return endpoints.` [M2:TurmiteLean/Highways/ZeroTours.lean:93]; the footprint only grows, and `theorem distinct (w : Word) (t : Nat) : (sites w t).Nodup := by` [M2:TurmiteLean/Highways/AreaClock.lean:15] with `x ∈ sites w t ↔ Seen w t x` [M2:TurmiteLean/Highways/AreaClock.lean:20] makes it one set of m cells; since 0 < a, row 5 turns this into V_a = V_b.
3. Hence, for m ≥ 1, zeroGap m < 2m·4^m (an empty gap is 0); Z(n) < (8/3)·n·4^n by the recursion `| k+1 => zeroWork a k + zeroGap (a+k)` [M2:TurmiteLean/Highways/ZeroTours.lean:120].

Paper inference (mine), shorter: row 6 applied to the prefix before the (n+1)-st eight-colour first hit, with `H4 j-R j≤2*(j-1) ∧ H8 j = R j + H4 j := by` [M2:TurmiteLean/Highways/TourStarts.lean:78], gives H4(n+1) ≤ H8(n+1) ≤ 4n·4^n; and since t < H4(A(t)+1), t < 4·A(t)·4^A(t), so A(t) ≥ log₄ t − log₄ log₄ t − O(1). This supersedes my pass-1 derivation of the same order through non-repetition. Route A is the distance from 4^m to a polynomial in m.

### 3.3 Route B: the joint-dyadic route

*The four statements.* (a) All active tiers at one cut: `def BudgetAt (B n : Nat) := ∀ j, 0<j → j≤tiers n → 2^j*tail (threshold j) n≤B*n` [M5:LLRR-moving-tail-20261122/proof/PivotDetours.lean:116]; at N = 2^(k+2) the joint condition `strong k` is the gate and a two-sided signed debit at every active higher tier, `2*(m:Int)≤misses m (3*m) ∧ ∀ b, b+3≤tiers N →` [M5:LLRR-joint-dyadic-35/proof/CommonCut.lean:88]. (b) Failure counts: `def failures (J a n : Nat) := total (fun p=>if good J p then 0 else 1) a n` [M5:LLRR-joint-dyadic-35/bounds/SparseShells.lean:10], and fewer than ⌊2^h/(h+2)⌋ failures on band h give `∃ k, 2^h≤k ∧ k+2≤2^(h+1) ∧ strong k := by` [M5:LLRR-joint-dyadic-35/bounds/ExponentBands.lean:32]. (c) The second moment (row 17), a counting inequality on the minimum normalised margins of a band, with no dynamics. (d) The cofinal common cut, `∀ t, ∃ k,t≤k ∧ strong k := by` [M5:LLRR-joint-dyadic-37/proof/MomentCount.lean:131].

*The chain and where it stops.* The open concentration premise gives cofinal `strong k` (row 18), and each such cut pays the gate and the signed part (row 19). The next link needs `upper`, whose first conjunct is the room, `(∃ z, 5*(2:Int)^j*ceiling r z s a (N-a) ≤ 6*(2:Int)^r*N) ∧` [M5:LLRR-dyadic-suffix-20261122/bounds/DyadicMoment.lean:19]. `strong` lacks it; a search of the 249 fetched `.lean` files found no theorem supplying it from `strong`; it fails at 16,384 (row 26) and is open on late common cuts (row 29). With the room as a further premise: cofinal suffix and budget tests, cofinal bounded log charge, a strictly increasing cofinal tight cut, and along it `∃ j₀, ∀ j, j₀≤j → k*(mass (cut j)).sqrt<cut j := by` [M5:LLRR-fixed-band-20261121/proof/BandEscape.lean:155] — an upper bound on area by the return index. No statement I read takes any of this to Z, to T_N or to a lower bound on A(t): the reviewed statements stop at cofinal cuts, on the tour-index axis.

*The four cautions.*
- Late good cuts are not an all-time bound [CM:commission_gci.txt:153]: not supplied — every conclusion has the form ∀e ∃k ≥ e, and `strong` itself fails at some cuts (row 23).
- Separate sequences are not a common sequence [CM:commission_gci.txt:154]: supplied for the gate and the signed parts (`good` asks every tier at one annulus; one k), as the M5 itself insists: `Existence of separate arbitrarily late cuts for the gate and each signed test does not establish this common quantified condition.` [M5:LLRR-joint-dyadic-35/proof/REPORT.md:30]; not supplied for the room.
- Finitely many tested tiers [CM:commission_gci.txt:155]: the definitions quantify over the growing active set; the evidence covers tiers through 6 on band 4 and tier 7 on five of the 32 exponents of band 5: `The finite records give no such quantifier.` [M5:LLRR-joint-dyadic-35/proof/REPORT.md:79]
- Interpolation [CM:commission_gci.txt:156]: supplied by monotonicity where a premise holds at every scale (rows 11, 16, 21); not supplied between bands, where a cut is guaranteed only somewhere in [2^(2^h), 2^(2^(h+1))], nor from tour counts to physical time.

*Tiers and tested lengths.* At return index N, `def tiers (n : Nat) := (n.log2+2).log2+1` [M5:LLRR-log-charge-20261121/proof/MovingTiers.lean:91] tiers are active; tier j counts tours longer than `def threshold (j : Nat) := 4^j` [M5:LLRR-log-charge-20261121/proof/MovingTiers.lean:6] steps, so the longest tested length is 4^tiers(N) ≤ 4(⌊log₂ N⌋+2)²: 6 tiers and 4,096 steps at N = 2³⁷, against `The longest took **8,921,556** steps.` [M5:LLRR-tour-tightness-20261121/REPORT.md:20] in the 40T window. Longer tours are counted, never measured.

### 3.4 The missing link

*What relates the scales.* Rank and time: row 3. Index and time: positivity, `TurmiteLean.Parity.returnTime σ₀ hs i < TurmiteLean.Parity.returnTime σ₀ hs (i + 1)` [M2:docs/m6_stage13_reachability_exclusion_evidence/theorem_statements.txt:37327], and the tour ceiling L_i ≤ 2·A(T_(i+1)) — M5-only as the private lemma of row 10, and one short lemma from the integrated `(D : List Cell) (covers : ∀ t, a≤t → t<b → (fast t).cell∈D) : b-a≤2*D.length := by` [M2:TurmiteLean/Highways/ZeroTours.lean:43] with `mem_sites` (not proved here). Index and area: only upper bounds (row 10, the area–tail inequality; row 21, along tight cuts). Paper inference (mine): the area–tail inequality at P = 0 gives mass(N) < (2N+2)², so T_N < 2N(2N+2)² — time is at most cubic in the index, unconditionally (M5-only ingredients).

*What does not.* Tail counts give no lower bound on area, do not separate the zero-gain tours that Z charges from productive ones, and miss the long tours that carry most of the time near 40T (row 26).

*The missing link* is (ML): N ≤ c·mass(N)^r for every N ≥ 1, an all-time power-law bound of the return index by the area (the coordinator's W). Every area statement of route B points the other way.

### 3.5 The recommended next theorem, and the weakest missing statement

*The open statement in the M2's own terms* (coordinator's formulation, checked here):

> (EV) there are C and q such that any two returns i < j with V_i = V_j of m cells satisfy T_j − T_i ≤ C·m^q,

a polynomial strengthening of row 7. It is equivalent, up to exponents, to the four other forms (paper inferences; the gap identification is §4's bridge):

| From | To | Argument |
|---|---|---|
| (EV) with q | (G): Z(n) ≤ C·n^(q+1) | each gap is an equal-visited run or empty, and Z is the sum of the gaps |
| (G) with p | (EV) with p | an equal-visited pair lies inside one gap, so T_j − T_i ≤ zeroGap m ≤ Z(m) |
| (EV) with q | (PE): at most C·m^q tours per gap | tours have positive length |
| (PE) with q | (EV) with q+1 | the tour ceiling gives at most 2m steps per tour |
| (G) with p | t ≤ C·A(t)^p for t ≥ 1 | sharp zero clock in its time form |
| t ≤ C·A(t)^p | (G) with p | discoveries before the (n+1)-st first hit, and `m≤area w (hit w m) ∧ ∀ u, u<hit w m → area w u<m := by` [M2:TurmiteLean/Highways/AreaClock.lean:87] |
| t ≤ C·A(t)^p | (ML) with r = p | T_N ≥ N, from positivity and `TurmiteLean.Parity.returnTime σ₀ hs 0 = 0 ∧` [M2:docs/m6_stage13_reachability_exclusion_evidence/theorem_statements.txt:8964] |
| (ML) with r | t ≤ C·A(t)^(3r) | the cubic bound of 3.4 (M5-only ingredients) |

Each form is the conclusion restated; no justified next theorem with dynamical content weaker than the conclusion emerges.

*The one recommended next theorem: the plateau reduction* (coordinator's proposal; I concur). It is formal and unconditional, provable from named existing results, and has NO new dynamical content. (a) The returns with one stored visited set of m cells are exactly those numbered tour(H4 m)+1 through tour(H4(m+1)), the returns of the m-th zero gap, and every pair 0 < i < j with V_i = V_j lies in one such run. (b) zeroGap m < 2m·4^m, Z(n) < (8/3)·n·4^n, H4(n+1) ≤ 4n·4^n and t < 4·A(t)·4^A(t). (c) (EV) ⇔ polynomial Z ⇔ a power-law lower bound on A, with the exponents above. It needs only integrated statements and M2 library statements — among them `seen_at_return`, `zero_gap_flat`, `distinct`, `mem_sites`, `hit_spec`, `bracket`, `physical_offset`, `confined_prefix` and `sharp_zero_area` of the integrated modules, and `equal_visited_returns_duration_lt`, `equal_visited_returns_index_pos`, `atOrigin_W_returnTime`, `returnTime_succ` and `returnTime_lt` of the library; the forms (PE) and (ML), which need M5-only lemmas, can stay outside it. Its use: it turns the growth question into one inequality about a theorem the M2 library already owns, states an explicit unconditional (logarithmic) area bound on the M2 — I did not search the library for an earlier one, so I do not call it the first — and fixes what determination on R does and does not contribute (§4). Why not (PE) as the target: it is the same inequality counted in tours, and needs the tour ceiling; (EV) is stated in the M2's own objects.

*What stays open.* (EV) is the single open dynamical inequality. No statement I read bounds an equal-visited run below the exponential baseline; long productive tours lie outside the runs, and tours inside a run have at most 2m steps, so (EV) must control their number. A sequence of runs with superpolynomially many returns in m refutes (EV) and, by (c), every power-law lower bound on A. On the measured ranks (row 24), any equal-visited pair of m cells has T_j − T_i ≤ Z(m) ≤ m²/4, so a refutation lies beyond m = 188,724,199.

*The weakest missing dynamical statement (native form).* There are C and q such that any two returns of the blank LLRR history with the same stored visited set of m cells are at most C·m^q physical steps apart — a polynomial strengthening of the M2's exponential `equal_visited_returns_duration_lt`, equivalent by the plateau reduction to a power-law lower bound on the four-colour footprint.

## 4. Determination on R

The M2 target is `TurmiteLean.Parity.determinedByData_iff_oddBlankReturnDataInjective : TurmiteLean.Parity.DeterminedByData ↔` [M2:docs/m6_stage13_reachability_exclusion_evidence/theorem_statements.txt:37272], with `∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → TurmiteLean.Parity.BlankReturnDataEq i j → i = j` [M2:docs/m6_stage13_reachability_exclusion_evidence/theorem_statements.txt:37242]; BlankReturnDataEq is `visitedIter i blank emptyVisited = visitedIter j blank emptyVisited ∧` [M2:TurmiteLean/Parity/ReturnDataBridge.lean:58] `(∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) ∧` [M2:TurmiteLean/Parity/ReturnDataBridge.lean:59] `stageRecord (lapIter i blank) (visitedIter i blank emptyVisited) =` [M2:TurmiteLean/Parity/ReturnDataBridge.lean:60]. For LLRR the rotor is the high bit: `have turns : ∀ a : Fin 4, llrr.turns[a.val]?.getD .left = Parity.rotorOf a := by decide` [M2:TurmiteLean/Highways/WordWalker.lean:65].

| | M6 permitted data (M2) | M5 correction bounds |
|---|---|---|
| Observed | at an odd return: record, rotor oracle off the material, visitedness oracle off dom(N), one half-edge: `∀ (j₁ j₂ : Nat) (R : StoredArcState) (o₁ o₂ : {c : Cell // ¬ R.Material c} → Rotor)` [M2:TurmiteLean/Parity/DeterminationEquivalence.lean:48] | per tour: `def actual (i : Nat) : View := make (L i) (fun u=>height i (4+u))` [M5:LLRR-joint-dyadic-37/proof/RepeatView.lean:41] (duration, grid heights, repeated cells); per band, totals over tour ordinals, `let a:=2^p; let s:=4^(k+1); let d:=3*s` [M5:LLRR-joint-dyadic-37/proof/MomentCount.lean:31] |
| Target | `historyParity blank blank_blockAligned j₁ e = historyParity blank blank_blockAligned j₂ e` [M2:TurmiteLean/Parity/DeterminationEquivalence.lean:56] | the signed repeated current of the next tour [M5:LLRR-joint-dyadic-37/proof/Collision.lean:18] |
| Index, age | excluded: `i is not permitted data` [M2:TurmiteLean/Parity/DeterminationEquivalence.lean:45]; `exchange predicates, N and π bits; no counter, index or age` [M2:docs/m6_current_data_determination_report.md:166] | not in the View; every total ranges over tour ordinals |
| Visit order | next lap: carried by its arcs and the tiling (my reading of the M6 report's Lemma A); earlier laps: absent | required: `first : Nat` [M5:LLRR-joint-dyadic-37/proof/RepeatView.lean:11], `firstLastBeforeClose : Bool` [M5:LLRR-joint-dyadic-37/proof/RepeatView.lean:14] |
| Crossing counts | next two laps stored, `c0 := visitCount σ` [M2:TurmiteLean/Parity/StageRecord.lean:37], `c1 := visitCount (lapSymbols σ)` [M2:TurmiteLean/Parity/StageRecord.lean:41]; earlier ones only through the parity field, which `is the sum modulo 2 of the visit counts` [M2:docs/m6_current_data_determination_report.md:149]; history forbidden as input: `any datum chosen from the history beyond the above` [M2:docs/m6_current_data_determination_report.md:55] | none before the tour opens; repeats within the window only |
| Bits | `the permitted data read bit 1 (the rotor) of every symbol directly, and bit 0 directly only on K2` [M2:docs/m6_current_data_determination_report.md:59] | the lap reads only opening rotors (row 12); the current reads opening colours: `At any living probe c, let Φ(c) take values −1, 0, +1, 0 on opening colours 0, 1, 2, 3.` [M5:LLRR-joint-dyadic-35/proof/REPORT.md:34] |
| Derived, assumed | record derived: `observeArcs σ₀ i = stageRecord (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) := by` [M2:TurmiteLean/Parity/StageRecord.lean:79]; oracle correctness assumed: `RealisesArcs R blank j₁ → RotorOracleCorrect blank blank_blockAligned j₁ R o₁ →` [M2:TurmiteLean/Parity/DeterminationEquivalence.lean:51] | View derived from `noncomputable abbrev model (i n : Nat) := run n (initial (field i) emptyVisited zeroCounters)` [M2:TurmiteLean/Highways/GrowthClock.lean:15]; late values assumed (`agrees`, row 25); the collision tours derived inside Lean (row 22) |

*The collision theorem* (row 22) compares two literal tours, `Zero-based tours 2,023 and 10,057 both take 44 physical steps.` [M5:LLRR-joint-dyadic-37/proof/REPORT.md:31] It proves that no function of the View equals the signed current along the orbit (no exact decoder) and that a sound bracket has width at least 24 at the shared View; `The theorem concerns this particular record representation.` [M5:LLRR-joint-dyadic-37/proof/REPORT.md:31] It says nothing about BlankReturnDataEq or historyParity.

*The chronology results against the M5 objects.* `returns_even_cell_raised` needs i < j and equal rotor fields, `(∀ x, rotorOf (lapIter j σ₀ x) = rotorOf (lapIter i σ₀ x)) →` [M2:TurmiteLean/Parity/ReturnChronology.lean:43], and gives a cell even at i and raised by one at j. Paper inference (mine), from the frozen-rotor lemma of row 12: a lap reads only the opening rotors, so equal rotor fields open identical tours with equal Views. Hence the M5's collision pair has different rotor fields — `The tours differ at relative ages 1 and 3 between grid endpoints.` [M5:LLRR-joint-dyadic-37/proof/REPORT.md:31] — so the chronology hypothesis fails for it, and so does BlankReturnDataEq (its rotor conjunct), although both indices are odd. For pairs that satisfy the hypothesis the View is constant; the M2 then gives a raised even cell and, by `∃ e, TurmiteLean.Parity.historyParity σ₀ hb i e ≠ TurmiteLean.Parity.historyParity σ₀ hb j e` [M2:docs/m6_stage13_reachability_exclusion_evidence/theorem_statements.txt:37296], a half-edge with different labels, but locates neither in the M5 window, so no bracket width is restricted. `not_later_return_of_changed_odd`, `(∀ x, τ x ≠ lapIter i σ₀ x → parity (lapIter i σ₀ x) = 1) → ∀ j : Nat, i < j → lapIter j σ₀ ≠ τ := by` [M2:TurmiteLean/Parity/ReturnChronology.lean:74], excludes among later returns with i's rotor field only those whose field differs from σ_i at odd cells alone — no pair the M5 uses.

*The bridge between the two problems* (coordinator's proposal, checked here). By 3.5 (a), the returns with one stored visited set form one run, the returns of one zero gap. The converse uses `TurmiteLean.Parity.AtOrigin (TurmiteLean.Parity.W σ₀ (TurmiteLean.Parity.returnTime σ₀ ⋯ i))` [M2:docs/m6_stage13_reachability_exclusion_evidence/theorem_statements.txt:37382]: a positive return is never a first-hit time, so H4 m < T_i and the pair starts no earlier than finish(H4 m); it ends no later than start(H4(m+1)). With `theorem equal_visited_returns_index_pos : ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited → 0 < i := by` [M2:TurmiteLean/Parity/EqualVisitedDuration.lean:44] and the first conjunct of BlankReturnDataEq, every collision pair of the M2 target lies inside one zero gap of the M5 clock. The two open problems therefore concern the same runs: determination asks whether the permitted data are injective on the odd returns of each run, growth whether each run is polynomially short. Neither implies the other. Injectivity bounds a run only by the number of possible data on m cells — exponential, no better than 3.2 — so it gives no polynomial growth; a polynomial run length gives no injectivity; and the M2 already bounds a collision pair's duration exponentially, on its corner-excluded carrier (row 7).

*A note on the integrated clock itself* (orchestrating session's addition). The crossing clock imported in this milestone is defined through the walker state's crossing counters at returns, `(W Parity.blank (T i)).counters p % 2` [M2:TurmiteLean/Highways/EdgeClock.lean:14]: historical information that the walker state carries. It is used inside theorems about times and areas only; nothing in this milestone adds it, an index, a starting field or a past trajectory to the M6 access model as an oracle.

*The mismatch, beside the bridge.* (1) Different targets: a historical crossing parity of one half-edge, against the next tour's signed current. (2) The chronology acts only on equal-rotor pairs, where the View cannot separate tours; the M5's width bound comes from a pair with different rotor fields. (3) The M5 bounds need visit order within tours and sums over ordinal ranges, inputs the M6 contract excludes. One-way observation bridge (paper inference, mine): at an odd return the permitted data give the rotor everywhere and bit 0 on the cells of the next lap (the M6 report's Lemma A, `PAPER DEDUCTION (⇒); PROVED pieces (⇐)` [M2:docs/m6_current_data_determination_report.md:14]), hence by row 12 the View; the collision is a collision in a smaller observation type and evidence for neither answer to `OddBlankReturnDataInjective`.

### Not checked (sections 3 and 4)

- Nothing was compiled or evaluated. Paper inferences (mine): the equivalence of polynomial Z with polynomial growth; the dyadic all-time remark; the prefix route to H4(n+1) ≤ 4n·4^n and the logarithmic bound; the cubic time bound and (ML); identical laps for equal rotor fields; the one-way observation bridge. Paper inferences (coordinator's, checked here): the gap endpoints and the single footprint; zeroGap m < 2m·4^m and Z(n) < (8/3)·n·4^n; equal-visited pairs inside one gap; the (EV) equivalences.
- Not fetched: the literal and compact modules and every data file. Rows 23, 26 and the 7/4 part of row 24 rest on reports; every `agrees` premise and the archive premises rest on the reports' account of the measurements.
- Not opened: M2 modules outside the brief's lists — among them ConfinedDuration, whose `confined_interval_duration_lt` underlies rows 6 and 7 (I read the statements built on it, not it), Lap, Symbols and CornerAvoidance. I did not search the M2 library for an existing unconditional area bound.
- Left out: the growth-strategies four-cell pair against `returns_label_separation` — no statement I can cite identifies the integrated edge parity, `(W Parity.blank (T i)).counters p % 2` [M2:TurmiteLean/Highways/EdgeClock.lean:14], with `historyParity`, and the witness files were not fetched.
- The search behind 3.3 covers the 249 fetched `.lean` files only; the M6 access model is partly paper deduction (Lemma A).
- The M6 permitted data are taken from the M2's formal statements (`DeterminedByData`, `BlankReturnDataEq`, `stageRecord`) and from the M2 report on current-data determination; no M7 document was used, and the M6 and M7 documents in the protected trees were not read (orchestrating session's note).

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

## Review corrections, appended on 2026-11-25 by the M2 plateau-reduction milestone

The first 47,242 bytes of this file, everything above this section, are the report as committed in `d63245ca9a05aa0c9576e9ae7a532f96d553237b`, unchanged byte for byte (sha256 `2332055623cb97806fa2887d6a681be21262f26c063651b5bc8df50be0266bf7`). This section is appended after them, on the branch `lean/m2-plateau-reduction-2026-11-25`; the commit `d63245ca` is not amended, and the report above is not rewritten.

These corrections come from the independent Codex review of the growth-clock integration, as the author reported it in the commission of 2026-11-25, which is recorded verbatim in `docs/m2_plateau_reduction_instruction_verbatim.md`. Neither Claude party of this milestone (the orchestrating session, Claude Fable 5.2, and its subagent, Claude Opus 5.5) took part in that review or has seen its material, and nothing is said of the review here beyond the commission's own words. In the commission's words: “They qualify paper statements; they do not repair a defect in the integrated Lean proofs.” [CM:65] The paper statements concerned are in Summary items 3 and 4 and in sections 3.2, 3.5 and 4.

Tags: [R:n] is line n of the report above, and [R:n–k] runs from line n to line k, each line break with the indentation after it read as one space; [CM:n] is line n of `docs/m2_plateau_reduction_instruction_verbatim.md`. A text in curly quotation marks immediately before a tag is verbatim from there.

### (a) Logical implication

The unqualified “Neither implies the other” [R:250], concerning determination and polynomial growth, is withdrawn. The report makes the claim in two places:

- Summary item 4: “Determination asks whether the permitted data are injective along such a run, growth whether the run is polynomially short; neither implies the other (section 4).” [R:38–39]
- Section 4, the bridge between the two problems: “Neither implies the other.” [R:250], followed by its reasons, “Injectivity bounds a run only by the number of possible data on m cells — exponential, no better than 3.2 — so it gives no polynomial growth; a polynomial run length gives no injectivity; and the M2 already bounds a collision pair's duration exponentially, on its corner-excluded carrier (row 7).” [R:250]

Its mathematical claim is replaced by the commission's sentence: “No implication in either direction is established by the reviewed results.” [CM:47] The exponential counting argument of section 4 bounds a run, under injectivity, only by the number of possible data on m cells, which is exponential in m; it does not yield a polynomial bound. That is a limit of this argument: it does not establish that the two questions are logically independent, and it does not exclude a different argument. In the same way, the clause “a polynomial run length gives no injectivity” [R:250] is to be read only as: no reviewed result derives injectivity from a polynomial run length, which does not show that no such derivation exists. The last clause of that sentence, the M2's exponential bound on a collision pair's duration (row 7), is unaffected. Section 3.5 refers to the withdrawn claim where the plateau reduction “fixes what determination on R does and does not contribute (§4)” [R:226]; read with this correction, section 4 places the two questions on the same runs, and it does not establish an implication between them in either direction.

### (b) Boundary conditions and exponents

*(b1) Positive ranks in the exponential bounds.* The strict inequality Z(n) < (8/3)·n·4^n requires n ≥ 1; Z(0) = 0, the empty sum of gaps, is stated separately (at n = 0 the strict inequality would read 0 < 0). The report states the inequality without that condition in three places:

- Section 3.2, paper step 3: “Hence, for m ≥ 1, zeroGap m < 2m·4^m (an empty gap is 0); Z(n) < (8/3)·n·4^n by the recursion” [R:179];
- Section 3.5, part (b) of the plateau reduction: “(b) zeroGap m < 2m·4^m, Z(n) < (8/3)·n·4^n, H4(n+1) ≤ 4n·4^n and t < 4·A(t)·4^A(t).” [R:226];
- The list of paper inferences not checked (sections 3 and 4): “zeroGap m < 2m·4^m and Z(n) < (8/3)·n·4^n” [R:258].

Corrected, in all three: Z(n) < (8/3)·n·4^n for n ≥ 1, and Z(0) = 0. The last two also state zeroGap m < 2m·4^m without its positive-rank condition; it is a bound for m ≥ 1, as line 179 says (at m = 0 its right-hand side is 0). The bounds H4(n+1) ≤ 4n·4^n and t < 4·A(t)·4^A(t) in those lines carry no such condition and, on paper, need none: at n = 0 the first reads H4(1) ≤ 0, which holds because H4(1) = 0 (the head occupies the origin at time 0), and A(t) ≥ 1 for every t.

*(b2) Positive rank and positive return in the plateau correspondence.* In two statements of the correspondence the conditions are not explicit:

- Section 3.5, part (a) of the plateau reduction: “(a) The returns with one stored visited set of m cells are exactly those numbered tour(H4 m)+1 through tour(H4(m+1)), the returns of the m-th zero gap, and every pair 0 < i < j with V_i = V_j lies in one such run.” [R:226]
- Section 4, the bridge: “By 3.5 (a), the returns with one stored visited set form one run, the returns of one zero gap.” [R:250]

Corrected (on paper): for every rank m ≥ 1 and every positive return i > 0, A(T_i) = m holds exactly when tour(H4 m)+1 ≤ i ≤ tour(H4(m+1)), that is, when i is a return of the m-th zero gap, and exactly when V_i is the footprint at H4 m, the m cells occupied at times 0, …, H4 m; every pair 0 < i < j with V_i = V_j lies in one such run. Both conditions concern the start of the walk ([V4] in section 2B): the inclusive footprint holds the origin from time 0, so it has m cells at H4 m only for m ≥ 1; and A(T_0) = 1 while the stored visited set of return 0 does not yet contain the origin, so at i = 0 the area condition holds for m = 1 while the other two fail: return 0 lies in no run, and its stored visited set, which lacks the origin, is not the footprint at any time.

*(b3) p ≥ 1 when the linear term of the crossing clock is absorbed.* Passing from a bound on Z to a bound of time by area absorbs the linear term of the crossing clock, the 2n in t < 2·Z(n) + 2n with n = A(t) (`sharp_zero_area`, section 2C), into a polynomial of degree p, and that requires p ≥ 1. The condition is missing in two places:

- Section 3.2: “Paper inference (mine): "Z(n) ≤ B·n^p for all n" is therefore equivalent to "t ≤ C·A(t)^p for all t ≥ 1" — not a weaker sufficient condition.” [R:170]
- The table of section 3.5, in the row whose cells read “(G) with p” [R:219] and “t ≤ C·A(t)^p for t ≥ 1” [R:219].

Corrected: for p ≥ 1, Z(n) ≤ B·n^p for all n is equivalent to t ≤ C·A(t)^p for all t ≥ 1, and that row leads from (G) with p ≥ 1. Part (c) of the plateau reduction, “(c) (EV) ⇔ polynomial Z ⇔ a power-law lower bound on A, with the exponents above.” [R:226], takes its exponents from that table and carries the same condition.

*(b4) An existential equivalence over the exponents.* The report's equivalence between (EV) and a power-law lower bound on the footprint is an equivalence of existential statements over the polynomial exponents: a bound of the form C·m^q on the durations of the plateaus (the equal-visited runs) holds for some C and some q ≥ 1 if and only if a bound t ≤ K·A(t)^p for all t holds for some K and some p ≥ 1. It does not preserve the exponent of the plateau-duration bound: a bound O(m^q) on each plateau yields O(n^(q+1)) cumulative work by summation, and the argument then gives a time–area bound with exponent q+1. In the other direction the table of section 3.5 keeps the exponent, from “t ≤ C·A(t)^p” [R:220] to “(G) with p” [R:220] and from “(G) with p” [R:216] to “(EV) with p” [R:216]. Section 3.5 allows for a change of exponents in “It is equivalent, up to exponents, to the four other forms” [R:211], and its table row from “(EV) with q” [R:215] to “(G): Z(n) ≤ C·n^(q+1)” [R:215] states the loss of one. Two statements omit the distinction:

- Summary item 3: “(EV): there are `C` and `q` such that any two returns of the blank LLRR history with the same stored visited set of `m` cells are at most `C·m^q` steps apart — a polynomial strengthening of the M2 library's exponential `equal_visited_returns_duration_lt`, equivalent on paper to a power-law lower bound on the footprint.” [R:27–30]
- Section 3.5, the native form: “There are C and q such that any two returns of the blank LLRR history with the same stored visited set of m cells are at most C·m^q physical steps apart — a polynomial strengthening of the M2's exponential `equal_visited_returns_duration_lt`, equivalent by the plateau reduction to a power-law lower bound on the four-colour footprint.” [R:230]

In both, the equivalence is the existential one just stated, the exponent passing from q to q+1; so is the equivalence of part (c) of the plateau reduction, quoted under (b3).

### (c) Collision scope

The Summary's “every `BlankReturnDataEq` pair” [R:37] is qualified as “every distinct odd collision pair” [CM:63]. The sentence is in Summary item 4: “A bridge of objects, on paper: every `BlankReturnDataEq` pair lies inside one zero gap of the growth clock.” [R:36–37]

Corrected (on paper): every distinct odd collision pair, that is, every pair of odd returns i ≠ j with `BlankReturnDataEq i j`, lies inside one zero gap of the growth clock. The statement is conditional: it asserts neither that such a pair exists nor that none exists. It matches the determination target quoted in section 4, which concerns odd returns i and j with `BlankReturnDataEq i j`, and the body's argument, which concludes for “every collision pair of the M2 target” [R:250]. The general equal-visited-set result may be stronger, but it must carry its exact index hypotheses: two returns i < j with V_i = V_j, from which 0 < i follows by `equal_visited_returns_index_pos`, quoted in section 4.

This section is appended by the M2 plateau-reduction milestone, commissioned to formalise the plateau reduction in Lean; that milestone's report, `docs/m2_plateau_reduction_report.md`, says what was proved. The section was drafted by the milestone's subagent (Claude Opus 5.5), edited by its orchestrating session (Claude Fable 5.2), and checked by each against the commission and the report above.

## Review corrections, appended on 2026-11-26 by the M2 plateau-separation audit

The first 57,755 bytes of this file, everything above this section, are the report as committed in `f0f5a9ca940f980b51dc50a51460be5b7a199099`, unchanged byte for byte (sha256 `406c8ffc868f09fd10c24bc009ffe593c166a7ce6e815dafd20e138092169492`); they include the section appended by the M2 plateau-reduction milestone. This section is appended after them, on the branch `docs/m2-plateau-separation-audit-2026-11-25`; no commit is amended (neither `d63245ca` nor `f0f5a9ca`), and nothing above is rewritten. Its two corrections are those that the commission of the M2 plateau-separation audit, recorded verbatim in `docs/m2_plateau_separation_audit_instruction_verbatim.md`, directs to this report: (a) endpoint order and (c) earlier audit bookkeeping. Correction (b), on exponent zero, concerns `docs/m2_plateau_reduction_report.md` and is appended there.

Tags: [R:n] is line n of the report above; [CS:n] is line n of `docs/m2_plateau_separation_audit_instruction_verbatim.md` (line n of the commission is line n+6 of that record); [M2:p:n] is line n of the file p of the repository at `f0f5a9ca`; [RJ:n] is line n of the review's `RESULT.json`, in the byte copy described under (c). A text in curly quotation marks or in backticks immediately before a tag is verbatim from that line.

### (a) Endpoint order in section 3.2, step 2

The commission: “Append to the growth-clock integration report the qualification missing from section 3.2, step 2: the argument concluding V_a = V_b requires a ≤ b, where” [CS:43] “a = tour(H4 m) + 1,” [CS:45] “b = tour(H4(m+1)).” [CS:46]

The affected sentences. Step 1 fixes the two indices: “finish(H4 m) = T_a with a = tour(H4 m) + 1 ≥ 1, and start(H4(m+1)) = T_b with b = tour(H4(m+1)).” [R:177] Step 2 then states: “2. One footprint. The area is m on the whole closed interval, `including both of its north-return endpoints.`” [R:178], and concludes: “makes it one set of m cells; since 0 < a, row 5 turns this into V_a = V_b.” [R:178] The notation of section 3 speaks of the same object as an interval: “the m-th zero gap is the closed interval [finish(H4 m), start(H4(m+1))].” [R:131]

The qualification. The flatness theorem behind step 2 has the hypotheses `(lo : finish (H4 m) ≤ t) (hi : t ≤ start (H4 (m+1))) : area llrr t=m := by` [M2:TurmiteLean/Highways/ZeroTours.lean:95]. At t = T_a and at t = T_b they require T_a ≤ T_b, and return times increase strictly with the index, so the argument of step 2 concludes V_a = V_b only when a ≤ b. For a rank m ≥ 1, with a the plateau module's `noncomputable def firstReturn (m : Nat) : Nat := tour (H4 m) + 1` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:55] and b its `noncomputable def lastReturn (m : Nat) : Nat := tour (H4 (m+1))` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:57], there are three cases, and the reviewed plateau lemmas of `TurmiteLean/Highways/Plateau/Geometry.lean` state each of them correctly:

- **Empty, a > b.** Then a = b + 1, by `theorem firstReturn_le_lastReturn_succ (m : Nat) (pos : 0 < m) : firstReturn m ≤ lastReturn m + 1 := by` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:270]; this happens exactly when both discoveries lie in one tour, `(lastReturn m < firstReturn m ↔ tour (H4 (m+1)) = tour (H4 m)) := by` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:278] (`empty_iff_same_tour`); no positive return has area m, `∀ i : Nat, 0 < i → area llrr (T i) ≠ m := by` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:289] (`empty_no_return`); and the gap is zero, `theorem zeroGap_eq_zero_iff (m : Nat) : zeroGap m = 0 ↔ lastReturn m ≤ firstReturn m := by` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:334]. Here the closed interval of [R:131] is empty, the flatness theorem says nothing at T_a or T_b, and step 2 establishes no equality between the endpoint visited sets V_a and V_b. None is needed: step 3 uses the case only as “(an empty gap is 0)” [R:179].
- **Singleton, a = b.** The equality V_a = V_b is an equality of one index with itself, and the duration is zero: `zeroGap m = 0 ∧ ∀ i : Nat, 0 < i → (area llrr (T i) = m ↔ i = firstReturn m) := by` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:297] (`singleton_return`). On paper, this audit finds that the case does not occur for m ≥ 1: by `theorem discovery_tour_even (j : Nat) (pos : 0<j) : tour (H4 j)%2=0 := by` [M2:TurmiteLean/Highways/TourStarts.lean:43] at m and at m + 1, a is odd and b is even (`docs/m2_plateau_separation_audit_report.md`). The lemma is not affected; no Lean file is changed.
- **Proper interval, a < b.** The argument of step 2 applies, and its conclusion is a Lean theorem: `0 < zeroGap m ∧ T (firstReturn m) < T (lastReturn m) ∧` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:312] with the last conjunct `visitedIter (firstReturn m) Parity.blank emptyVisited = visitedIter (lastReturn m) Parity.blank emptyVisited := by` [M2:TurmiteLean/Highways/Plateau/Geometry.lean:314] (`proper_interval`).

Corrected, on paper: for m ≥ 1, step 2 concludes V_a = V_b when a ≤ b (trivially when a = b; by `proper_interval` when a < b); when a > b the gap is zero and no equality between V_a and V_b is established. Step 3 and its bound zeroGap m < 2m·4^m for m ≥ 1 are unaffected. The same observation was first recorded, not as a correction, by the M2 plateau-reduction milestone: “section 3.2, paper step 2 (line 178) concludes `V_a = V_b` for `a = tour(H4 m)+1` and `b = tour(H4(m+1))` without” [M2:docs/m2_plateau_reduction_report.md:73]; it is appended here because this audit's commission directs it.

### (c) Earlier audit bookkeeping

*The nanoda partition.* The report's own figures stand: “3,766 declarations checked, no errors.” [R:20], and the audited set is “the 417 safe constants of the new modules with their complete dependencies” [R:276]. The split of the 3,766 declarations into new, library and core constants is stated not in this report but in its archived evidence, `docs/m2_growth_clock_integration_evidence/nanoda/README.md`, as “4 recursors; 106 of them private), 805 other constants of this project (the library modules they rest on) and” [M2:docs/m2_growth_clock_integration_evidence/nanoda/README.md:14] “2,544 constants of Lean's core library.” [M2:docs/m2_growth_clock_integration_evidence/nanoda/README.md:15], repeated in “The 805 library constants and 2,544 core constants in” [M2:docs/m2_growth_clock_integration_evidence/nanoda/README.md:47]. The M2 plateau-reduction milestone disclosed the correction (“is 417, 806 and 2,543 (one private library constant,” [M2:docs/m2_plateau_reduction_report.md:265]; “the split is 417, 806 and 2,543.” [M2:docs/m2_plateau_reduction_evidence/nanoda/README.md:128]). Recorded here, as the commission directs: “417 new, 806 library and 2,543 core declarations, total 3,766. The total and proof-checking result are unchanged. Do not edit the archived README.” [CS:60] The split of record is 417 new, 806 library and 2,543 core declarations, total 3,766; the total and the proof-checking result of that audit are unchanged; the archived README is not edited, and its lines 14–15 and 47 keep the earlier figures.

*The independent Codex review of `f0f5a9ca`, in the commission's words.* “Record the independent Codex review accurately. Codex rebuilt the 167-module plateau dependency closure, regenerated all 106 new kernel records, obtained the byte-identical export and independently ran nanoda successfully on 3,685 declarations. Codex found no defect in the Lean results and checked the exponent-zero counterstatement in an isolated review file.” [CS:62] Neither Claude party of this audit (the orchestrating session, Claude Fable 5.2, and its subagent, Claude Opus 5.5) took part in that review.

*What this audit did with it.* The commission names the review's JSON, “/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/plateau-review-f0f5a9ca-20261125/RESULT.json” [CS:65], and directs: “Distinguish reading that evidence from reproducing its checks. Do not rerun them.” [CS:67] The orchestrating session read that file and made a byte copy of it (951 bytes, 22 lines, sha256 `0a0ea5c7fa97660a97381a596b621630b4e445bc6c20d713bdb10cfd1c1d948b`), kept as `docs/m2_plateau_separation_audit_evidence/codex_review_RESULT.json`; the subagent read the copy, not the original. Neither opened anything else in the review folder. Its fields, against each clause of the commission's record (verbatim from the copy):

- the reviewed commit: `"commit": "f0f5a9ca940f980b51dc50a51460be5b7a199099",` [RJ:2];
- “rebuilt the 167-module plateau dependency closure”: `"modules": 167,` [RJ:4] and `"build_seconds": 114.7447111250367,` [RJ:9];
- “regenerated all 106 new kernel records”: `"kernel_records": 106,` [RJ:5] and `"safe_roots": 106,` [RJ:6]; the plateau milestone's own audit list has the same number, “`plateau_kernel_axiom_audit.txt` (106 constants by defining module, private and auxiliary ones included:” [M2:docs/m2_plateau_reduction_report.md:227];
- “obtained the byte-identical export”: `"export_sha256": "98b1485d156bcf046be4d249c958b201c638792a2802c9bfd9e435088cf8d4d4",` [RJ:7], the hash that the plateau milestone recorded for its own export, “98b1485d156bcf046be4d249c958b201c638792a2802c9bfd9e435088cf8d4d4” [M2:docs/m2_plateau_reduction_evidence/nanoda/README.md:99]; the two recorded hashes were compared as text, and no export was made;
- “independently ran nanoda successfully on 3,685 declarations”: `"nanoda_declarations": 3685,` [RJ:8]; the copy records the count, and no field of it states an exit status;
- “found no defect in the Lean results”: `"mathematical_proof_defects_found": 0,` [RJ:15];
- “checked the exponent-zero counterstatement in an isolated review file”: `"zero_exponent_counterstatement_lean_checked": true,` [RJ:14]; the copy does not name the file;
- the partition above: `"existing_nanoda_partition_correction": "Prior 3766 split: 417 new, 806 library, 2543 core; total unaffected.",` [RJ:20].

No field of the copy states that the review was independent; that clause, like every clause above, is the commission's. This audit read that evidence and reproduced none of the review's checks: no build of the closure, no regeneration of kernel records, no export, no nanoda run and no Lean check of the counterstatement was made by either Claude party.

This section was drafted by the subagent of the M2 plateau-separation audit (Claude Opus 5.5) and checked by its quotation script: every quotation above stands at the stated line of the stated file. The orchestrating session (Claude Fable 5.2) reviewed it, made three edits (the date in the heading, the remark on the singleton case and the sentence on the byte copy) and checked the quotations with its own script.
