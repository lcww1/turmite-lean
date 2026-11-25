# Sealed note, addendum 4 (orchestrating session) — written 2026-11-24 after reading the credit-carry package

Written while the subagent runs Phase A2; no draft of the paper audit exists. Sources read by me since
correction 3: `LLRR-credit-carry-20261121/REPORT.md` and `proof/REPORT.md` in full; declaration lines of
`proof/ApexCarry.lean` and the statement lines quoted below; the integrated statements as elaborated
(`gci/targets_out.txt`, my `conform_out.txt`). Expectations to be tested, not results.

## A4.1 Route A is already narrowed on the M5 (not integrated here), by kernel-checked statements
`ApexCarry.lean` (namespace `TurmiteLean.Highways.ApexCarry`; it imports EdgeClock, ValleyTurns and
`Parity.CornerVisits`):
- line 347, private: `tour_cap {i N} (before : i<N) : L i≤2*area llrr (T N)` — the tour ceiling I expected in S3
  exists there (from `tour_piece`).
- `root_count (N) : (rootTours N).length≤area llrr (T N)`;
  `root_work (N) : ((rootTours N).map L).sum≤2*(area llrr (T N)*area llrr (T N))`.
- `contour_stock (N) : contourCredit N≤2*mass N*(mass N-1)`, `stock_before_hit (n) : contourCredit (tour (H4 (n+1)))≤2*n*(n-1)`,
  `from_contour_credit (C) (paid : ∀ n, Z n≤C*contourCredit (tour (H4 (n+1)))) : ∀ n, Z n≤C*(2*n*(n-1))` (conditional).
- `from_sponsored (C) (paid : ∀ N, sponsoredZero N≤C*(mass N*mass N)) (t) : t≤(C+6)*(area llrr t*area llrr t)`
  (conditional) and
  `quadratic_iff_sponsored : (∃ C, ∀ n, Z n≤C*(n*n)) ↔ (∃ C, ∀ N, sponsoredZero N≤C*(mass N*mass N))`.
  Its proof uses `PrefixClock.quadratic_iff` and `PrefixClock.necessary`, which are NOT in the integrated set
  (they rest on Footprint's mass accounting and on `Parity.ReflectionLap`).
- Structure proved: every tour is a root (apex departure among the first two at its cell; at most `area` roots)
  or has a unique sponsor event two departures earlier at its apex cell, in an earlier tour of strictly higher
  apex diagonal (`causal_alternative`, `sponsor_unique`, `sponsor_injective`, `parent_order`); descendants of a
  fixed tour are finitely many (`basin_finite`) with NO uniform bound. The package's own stated next target: bound
  the unpaid length of sponsored zero-gain tours by a fixed multiple of deposits already earned.
- Empirical there: a 7/4-exponent finite bound to n = 188,724,199 (arithmetic certificate with measured
  premises); 1,346,849,118 zero-gain tours up to physical step 695,185,457,468; a 4-step parent sponsoring a
  12-step child by step 164 (refutes "a parent pays children up to its own length").

## A4.2 Decomposition I expect the audit to need: time = (tours per cell) × (time per tour)
- Unconditional from the integrated clock: T N = 2·oddTime N + bits (≤ 2·area), odd tours never discover, and
  (M5, `tour_cap`) every tour has length ≤ 2·area. Hence T N ≤ 2·N·A_N, and Z n ≤ 2n·(number of complete
  zero-gain tours before H4(n+1)) ≤ 2n·tour(H4(n+1)).
- So: polynomial physical growth ⇔ polynomial RETURN COUNT, i.e. (W) ∃ C q, ∀ N, N ≤ C·(area llrr (T N))^q.
  (⇐ by the ceiling; ⇒ because a tour has positive length, N ≤ T N.) W mentions no lengths; it is implied by
  every proposed sufficient statement (quadratic Z, sponsored bound, 7/4 law) and nothing weaker in polynomial
  form suffices. Measured: about 76 returns per cell at area 1.8×10⁷ (N ≈ A^1.26–1.29), so q > 1 is needed.
- Route B's predicates (tail of tour lengths among the first N tours, thresholds up to 4(log₂N+2)²) control the
  SECOND factor only, and only for short tours. Even an all-time, all-scale tail bound #{i<N : L i ≥ ℓ} ≤ B·N/√ℓ
  would give only T N ≲ B·N·√(A_N): no relation between N and A_N. Route B therefore cannot reach a growth lower
  bound without a separate return-count statement; the two routes are complementary, not alternatives.
- The only unconditional bound on returns per visited set is the counting bound (`confined_prefix`, exponential).

## A4.3 What I would accept as the recommended next theorem (to compare with the subagent's blind pass)
1. First choice, with real but modest content: the unconditional reduction on the M2 baseline — the tour
   ceiling `L i ≤ 2*area llrr (T (i+1))` (available from the integrated `tour_piece`), `Z n ≤ 2*n*tour (H4 (n+1))`,
   and the equivalence "∃ C q, ∀ n, tour (H4 (n+1)) ≤ C*n^q ⇔ ∃ C p, ∀ n, H4 (n+1) ≤ C*n^p". Its dynamical content
   is nil (accounting), and the audit must say so; its use is to state the open problem in the M2's own index and
   to show exactly what route B lacks. A proposal that dresses W as "the next theorem" without saying that it is
   equivalent to the conclusion would be a restatement and must be rejected.
2. If the subagent proposes a dynamical statement, the tests: is it strictly weaker than quadratic Z and than the
   M5's sponsored bound; is it not equivalent to the conclusion by a one-line argument; does it survive the M5's
   three counter-tests (the 748-cell witness, the twelve-step child, the four-plateau shortfall); what measured
   quantity would refute it.
3. If neither holds up: "no justified next theorem; narrowed gap = W (equivalently the sponsored bound in
   quadratic form)" is the honest outcome, and the hand-back's item 3 is W.

## A4.4 Determination on R (addition to S5)
Determination is an injectivity statement about returns with equal data; growth is a counting statement about
returns with equal visited set. Injectivity bounds a plateau only by the number of admissible data on the
visited set (exponential), so neither implies the other; a collision in the M5's per-tour four-age View has no
bearing on `BlankReturnDataEq`. The M5 clock itself is defined through crossing-counter parities at returns
(`edgeBit i p := (W Parity.blank (T i)).counters p % 2`): historical information that the walker state carries
but that must not be added to the M6 access model as an oracle.
