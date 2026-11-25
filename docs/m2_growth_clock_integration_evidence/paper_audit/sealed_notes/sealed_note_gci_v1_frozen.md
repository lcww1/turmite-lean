# Sealed note of the orchestrating session — paper audit (commission §4, §5)

Written before any draft of the paper audit by the subagent exists (the subagent is in Phase A, which does not
ask for it). Sources I read myself, as fetched copies under `SP/gci_sources/m5/research/`: in full —
`LLRR-growth-strategies-20261121/REPORT.md`, `…/clock/REPORT.md`, `LLRR-dyadic-suffix-20261122/REPORT.md`,
`LLRR-joint-dyadic-35/REPORT.md`, `LLRR-joint-dyadic-36/REPORT.md`, `LLRR-joint-dyadic-37/REPORT.md`,
`LLRR-joint-dyadic-37/proof/REPORT.md`, the Lean modules WordWalker, FourLeftFourRight, GrowthClock, AreaClock,
ZeroTours, EdgeClock, `LLRR-joint-dyadic-35/bounds/ExponentBands.lean`, `LLRR-dyadic-suffix-20261122/bounds/DyadicMoment.lean`,
`LLRR-tour-tightness-20261121/envelope/TailRoute.lean`; in part (statement and definition lines) —
`LLRR-joint-dyadic-35/proof/CommonCut.lean`, `…/bounds/SparseShells.lean`, `LLRR-log-charge-20261121/proof/MovingTiers.lean`,
`LLRR-moving-tail-20261122/bounds/DyadicCuts.lean`, `…/proof/PivotDetours.lean`, `LLRR-fixed-band-20261121/proof/BandEscape.lean`,
`…/BandGeometry.lean`, `LLRR-credit-carry-20261121/proof/ApexCarry.lean`, Clock, DebtGrowth, Footprint, TourStarts,
Triple. NOT yet read by me: MomentCount.lean, Annular.lean, RepeatView.lean, Collision.lean, the scales package,
the M2-side statements for §5. Each point below is an expectation to be tested, not a result.

## S1 Classification (commission §4, first list)
- Unconditional, kernel-checked on the M5: the bridge (`ofParity_step`, `fast_parity`); the doubled-tour law
  (`both_passes`, `repeated_trace`, `first_clock`, `footprint_sandwich`, `footprint_at_offset`, `area_at_offset`,
  `physical_clock`); the edge clock (`edge_step`, `return_balance`, `bits_bound`, `even_partial`,
  `local_hit_clock`, `sharp_zero_clock`, `sharp_zero_area`); `prefix_capacity` (4·S(n) ≤ n² + 2n).
- Conditional implications: `sharp_quarter_area` (premise ∀ n, 4·Z n ≤ n·n); `transfer_quadratic` (premise
  zeroWork m m ≤ K·m²); the debt/pairs/triples theorems of Footprint, TourStarts, Triple, DebtGrowth, Clock;
  the sparse-scale criterion (scales/ZeroScale); `ExponentBands.cofinal_of_band_frequency`,
  `DyadicMoment.cofinal`, `MovingTiers.cofinal_budget`, `TailRoute.log_budget_band`, the MomentCount cofinal
  implication.
- Literal finite proofs (closed blank-orbit evaluations inside Lean): e.g. `FourLeftFourRight.early_turn_break`,
  TourStarts `early_returns`/`first_gap`, Triple `initial_allowance`, BlankDyads (first 128 returns), the early
  bands and annuli of the joint-dyadic packages, the collision's 227 chunk joins.
- Arithmetic certificates with measurement-agreement premises: Measured35, Cut36, Cut37, Band4, FiveAnnuli,
  FiveMoments, MomentBand4 and the like: kernel-checked arithmetic on operands that are ASSUMED equal to the
  measured physical quantities.
- Empirical observations: 4·Z(n) ≤ n² for n ≤ 188,724,199; the 7/12 exponent comparison; all pass/fail tables at
  2³³…2³⁷; the plateau ledgers.
- Open dynamical assertions: any all-n bound on Z; the frequency/concentration premises on arbitrarily late
  bands; simultaneous validity at arbitrarily late dyadic cuts.

## S2 Route A (uniform bound on Z)
`sharp_zero_clock` makes n + Z(n) the first-hit clock up to a factor 2, so a polynomial area lower bound is
EQUIVALENT (up to the exponent) to a polynomial bound on Z; the only unconditional bound in sight is exponential
(`confined_prefix`: s < 4m·4^m). Z(n) ≤ n·max_{m≤n} zeroGap m and zeroGap m ≤ Z m, so a per-plateau polynomial
bound is the same statement. Per-plateau linear bounds with constant 12 FAIL on the measured ledger (139
singletons, 14 pairs, one triple); pooled dyadic bounds hold on all measured doublings. I expect the weakest
missing statement to be: ∃ C p, ∀ n, Z n ≤ C·n^p (p = 2, C = 1/4 being the measured sharp form).

## S3 Route B (joint dyadic) — where the chain stops
- Active tiers at return N: `tiers N = (N.log2+2).log2+1` ≈ log₂log₂N; largest tested length
  `threshold (tiers N) ≤ 4·(N.log2+2)²` (`last_threshold`). Tours longer than that — which carry most of the
  physical time — are tested by no tier.
- `strong k` (CommonCut.lean:86): at N = 2^(k+2), the short-tour gate on [2^k, 2^(k+2)) and, for every active
  tier, the two signed budgets on that tier's own suffix. `cofinal_of_band_frequency` gives ∀ t, ∃ k ≥ t,
  strong k FROM the open frequency premise. That is where the joint-dyadic packages' own theorems stop:
  cofinal common cuts.
- Downstream theorems live in OTHER packages and are also tour-index statements: `DyadicMoment.cofinal`
  (needs, besides the corrections that `paid_at_common_cut` supplies, a ceiling hypothesis for every active
  tier — I do not see `strong` supplying it) ⇒ `suffixAt 1` and `BudgetAt 2` at cofinal powers of two;
  `MovingTiers.cofinal_budget` ⇒ `work logPrice n ≤ 2B·n` cofinally (bounded AVERAGE LOG-length);
  `TailRoute.log_budget_tight` ⇒ `Tight cut`; `log_budget_band` ⇒ along the cuts, C·√(area at return N) < number
  of tours with length in [16388, P].
- So even granted every open premise, the chain ends in tightness of the tour-length distribution along a
  cofinal sequence of return indices and an UPPER bound on √area by a count of medium tours. No statement in it
  bounds physical time, H4/H8, or Z. Missing links, as I see them:
  (i) cofinal cuts are not all-time bounds (time is monotone in N, so a bound at a later good cut does transfer
      back, but only with control of the gap to the next good cut — none is proved);
  (ii) separate cofinal sequences per tier would not do — here the cut IS common, that part is addressed;
  (iii) the active set has ~log log N tiers; a time bound needs every length scale up to the longest tour
      (≤ 2·area: a tour visits a cell at most twice), i.e. ~log(area) tiers, with weights 2^j that make the top
      tiers dominant;
  (iv) a tail bound in the return index N says nothing about discovery rank until N is related to the area;
      nothing proved relates them beyond area ≤ (2·#productive+1)² (BandGeometry) and N ≤ time/4.
- An unconditional bridge that I expect to be available from existing lemmas (`tour_piece`,
  `visitCount_le_two`): L i ≤ 2·area llrr (T (i+1)), hence T N ≤ 2·N·area(T N) and
  zeroGap m ≤ 2m·(number of complete tours in the gap). With it: polynomial growth ⇔ the number of returns
  before the (n+1)-st discovery is polynomial in n. Measured: N ≈ area^1.29 at 2³⁷.

## S4 Recommended next theorem (my current view; to be tested against the subagent's)
The weakest missing dynamical statement, in the M2's own variables: a polynomial bound on the return index of
discoveries — ∃ C q, ∀ n ≥ 1, tour (H4 (n+1)) ≤ C·n^q — equivalently (via the bridge and `sharp_zero_clock`) a
polynomial bound on Z. It is not a mere restatement only if it comes with the bridge lemma and with a mechanism;
I do not have a mechanism. If none emerges the honest outcome is "narrowed gap": growth ⇔ polynomial return
count; route B does not reach it. What would refute it: a family of plateaus whose number of zero-gain tours
grows faster than any power of the area. Known obstructions: the M5's reachable pairs that agree on footprint,
outer symbols, edge parities and local data but have different next tours (no scalar potential of those data);
the exponential size of the configuration space on a fixed footprint.

## S5 Determination on R (commission §5)
The M5 collision (tours 2,023 and 10,057: equal four-age record, repeat currents +12 and −12) is a collision of
a per-tour WINDOW record, an observation type that is neither the M6 stored state nor the M7 queries; the two
tours open at returns with different visited sets (there are discoveries between them), so `BlankReturnDataEq`
does not hold between them and nothing follows for `OddBlankReturnDataInjective` or `DeterminedByData` in
either direction. The M5 bounds use visit ORDER inside a tour window (which of two visits ascended), which the
M6 return data do not store. The M2 chronology results constrain pairs of RETURNS with equal rotor fields; I
expect a precise mismatch rather than a bridge: they say nothing about the orientation of repeated visits
inside one tour window. One possible point of contact to check: the growth-strategies witness (returns at
steps 26,464 and 26,480 with equal footprint, outer symbols and edge parities, differing at four axis-adjacent
cells) — whether those two returns have equal rotor fields, and what `returns_even_cell_raised` then says.
