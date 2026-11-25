# Orchestrator's own note (plateau reduction) — written before the subagent was briefed or launched

Written by the orchestrating session from the commission, the integrated sources (AreaClock, ZeroTours, GrowthClock,
TourStarts, Clock, VisitedBridge read in full; EdgeClock's final theorems), the library module EqualVisitedDuration
(read in full), the definitions of BlankReturnDataEq and OddBlankReturnDataInjective, and the previous report's
Summary, 3.2, 3.5 and 4. Purpose: my own derivations, to check the subagent's statements and its correction text
against. Nothing here is checked by Lean except where "elaborates" is said (review_pr/targets_fixed.lean: every
fixed statement elaborates against the baseline, exit 0, 19:44 GMT; nothing proved).

## Definitions as they are in the sources
- T i = returnTime blank … i; T (i+1) = T i + L i by `rfl` (GrowthClock.aligned uses it).
- tour t = (tour_at t).choose; start t = T (tour t); finish t = T (tour t) + L (tour t) = T (tour t + 1).
- bracket t : start t ≤ t ∧ t < finish t.
- sites w t: duplicate-free list (distinct), x ∈ sites w t ↔ Seen w t x (mem_sites); area w t = length.
- H4 m = hit llrr m = least t with m ≤ area llrr t (hit_spec; hit_exact: area = m for m ≥ 1). H4 0 = H4 1 = 0.
- zeroGap m = start (H4 (m+1)) − finish (H4 m) (natural subtraction).
- Z n = zeroWork 1 n = Σ_{k<n} zeroGap (1+k) = Σ_{m=1..n} zeroGap m. Z 0 = 0 by definition.
- sharp_zero_clock n: Z n + n ≤ H4 (n+1) ≤ 2 Z n + 2n; 2 Z n + n ≤ H8 (n+1) ≤ 4 Z n + 4n.
- sharp_zero_area t: t < 2 Z n + 2n with n = area llrr t.
- confined_prefix s carrier nd (∀ u ≤ s, (slow u).cell ∈ carrier): s < 4·|carrier|·4^|carrier| — for the EIGHT-colour
  walker `slow`.
- equal_visited_returns_duration_lt i j (i<j) (V_i = V_j as FUNCTIONS) L nodup (L presents V_i):
  T j − T i < 2·|L|·4^|L|. equal_visited_returns_index_pos: i<j, V_i=V_j ⇒ 0<i.

## Names: a_m = tour (H4 m) + 1, b_m = tour (H4 (m+1)), D_m = sites llrr (H4 m)
- finish (H4 m) = T a_m and start (H4 (m+1)) = T b_m hold for EVERY m, definitionally. zeroGap m = T b_m − T a_m.
- D_m nodup and membership = Seen llrr (H4 m): every m. Length m: needs m ≥ 1 (hit_exact).

## B. The interval, m ≥ 1
(i) a_m ≤ i ≤ b_m  ⇒ (ii) area (T i) = m: T a_m ≤ T i ≤ T b_m, then zero_gap_flat. No positivity of i needed.
(ii) ⇒ (i) NEEDS i > 0: at i = 0, area (T 0) = 1 but a_1 = 1 > 0. Proof for i > 0: H4 m ≤ T i by minimality. If
  i ≤ tour (H4 m) then T i ≤ start (H4 m) ≤ H4 m, so T i = H4 m; but at T i (i>0) the head is at the origin, already
  seen at time 0 < T i, contradicting hit4_first m (FirstAt). So a_m ≤ i. If b_m < i then T i ≥ finish (H4 (m+1)) >
  H4 (m+1), area ≥ m+1. So i ≤ b_m.
(ii) ⇔ (iii) ∀x, V_i x = true ↔ x ∈ D_m, for i > 0: Seen (T i) = V_i (seen_at_return, i>0). (ii)⇒(iii): H4 m ≤ T i,
  Seen (H4 m) ⊆ Seen (T i), both lists nodup of length m ⇒ same members (subset + equal finite cardinality; NOT
  cardinality alone). (iii)⇒(ii): same members, both nodup ⇒ equal length.
Cases: tour is monotone, H4 m < H4 (m+1) (rank_rises) ⇒ tour (H4 m) ≤ tour (H4 (m+1)), i.e. a_m ≤ b_m + 1.
- a_m > b_m ⇔ both discoveries in one tour; then NO positive return has area m (zeroGap m = 0 by truncation).
- a_m = b_m: exactly one return of area m; zeroGap m = 0.
- a_m < b_m: T a_m < T b_m, zeroGap m > 0, V_{a_m} = V_{b_m}.
- zeroGap m = 0 ⇔ b_m ≤ a_m (empty OR singleton) — for every m (T strictly increasing).

## C. i < j, V_i = V_j
0 < i (library). m := area (T i) ≥ 1 (area ≥ 1 always). Seen (T j) = V_j = V_i = Seen (T i) ⇒ area (T j) = m. Both in
[a_m, b_m] by B. T j − T i ≤ T b_m − T a_m = zeroGap m. Any nodup D presenting V_i has length m.
Odd corollary: i ≠ j odd with BlankReturnDataEq i j ⇒ same conclusions (use symmetry for j < i); oddness is not used
by the proof; it asserts no pair and decides nothing.

## 5. Exponential bounds
- zeroGap m < 2m·4^m (m ≥ 1): if b_m ≤ a_m it is 0 < 2m4^m; else library theorem at (a_m, b_m, D_m).
- 3·Z n < 8·n·4^n (n ≥ 1): induction. n=1: Z 1 = zeroGap 1 < 8, 3·Z 1 ≤ 21 < 32. Step: 3 Z(n+1) < 8n4^n + 3·2(n+1)4^(n+1)
  = (32n+24)·4^n ≤ (32n+32)·4^n = 8(n+1)4^(n+1). Careful: the step adds a STRICT bound to a strict bound; with naturals
  3·zeroGap ≤ 6(n+1)4^(n+1) − 3. Fine. At n = 0 the strict inequality FAILS (0 < 0): Z 0 = 0 is stated separately.
- H4 (n+1) ≤ H8 (n+1) ≤ 4n·4^n for all n. n = 0: H8 1 = 0. n ≥ 1: H8 (n+1) ≥ 1; carrier = sites word (H8 (n+1) − 1),
  at most n cells (hit_spec minimality), every u ≤ H8 (n+1) − 1 has its cell in it; confined_prefix gives
  H8 (n+1) − 1 < 4|D|4^|D| ≤ 4n4^n (monotone in |D|), hence ≤. H4 ≤ H8 from physical_clock/physical_offset
  (H8 j = R j + H4 j). NOT from sharp_zero_clock: 4·Z n + 4n with Z n < (8/3)n4^n would give (32/3)n4^n.
- t < 4·A(t)·4^A(t): t < H4 (A(t)+1) (else area ≥ A(t)+1) ≤ 4·A(t)·4^A(t).

## 6. Polynomial reduction — which direction needs what
- EVB q ⇒ Gap q: same constant, any q. Gap q ⇒ EVB q: same constant, any q (D.length = m).
- Gap q ⇒ ZW (q+1): Z n ≤ Σ C m^q ≤ C·n·n^q. Same constant, exponent +1, any q.
- ZW p ⇒ Gap p: zeroGap m ≤ Z m (a summand). Same constant, any p.
- ZW p ⇒ TA p: t < 2 Z n + 2n ≤ 2B n^p + 2n ≤ (2B+2)·n^p — the absorption n ≤ n^p NEEDS p ≥ 1 (n ≥ 1). K = 2B+2.
- TA p ⇒ ZW p: n = 0 trivial. n ≥ 1: t = H4 (n+1) − 1 has area n, so H4 (n+1) ≤ K n^p + 1; Z n + n ≤ H4 (n+1) gives
  Z n ≤ K n^p + 1 − n ≤ K n^p. Same constant, any p.
- Round trip EVB q ⇒ TA (q+1) ⇒ EVB (q+1): one exponent lost; the existential statements are equivalent, the
  exponent is NOT preserved by the equivalence EVB ⇔ ZW ⇔ TA (only by EVB ⇔ Gap and, for p ≥ 1, ZW ⇔ TA).

## The three corrections — what each must say (my expectation)
(a) The sentence "neither implies the other" (Summary item 4 and section 4, the bridge paragraph) is withdrawn as an
    unqualified claim. Replacement: "No implication in either direction is established by the reviewed results."
    Reason to give: the counting argument (injectivity bounds a run by the number of possible data on m cells) is
    exponential and yields no polynomial bound; that is a statement about one argument. It does not show logical
    independence and does not exclude another argument. Also "a polynomial run length gives no injectivity" was
    asserted without proof — same status.
(b) Z(n) < (8/3) n 4^n needs n ≥ 1; Z(0) = 0. In 3.5 (a): "exactly those numbered tour(H4 m)+1 through
    tour(H4(m+1))" needs m ≥ 1 and POSITIVE returns (return 0 has inclusive area 1 but empty stored set); the run
    may be empty. p ≥ 1 when the linear term is absorbed (table row "(G) with p → t ≤ C·A(t)^p"). "(EV) ⇔
    polynomial Z ⇔ power-law area with the exponents above": existential over exponents; O(m^q) per plateau gives
    O(n^(q+1)) cumulative.
(c) Summary item 4 "every BlankReturnDataEq pair lies inside one zero gap" → "every distinct odd collision pair"
    (the determination target; the body's argument). BlankReturnDataEq i i holds trivially; the general
    equal-visited statement (i < j, V_i = V_j) is stronger but carries its index hypotheses.
Attribution: the Codex review. They qualify paper statements; no defect in the integrated Lean proofs.
