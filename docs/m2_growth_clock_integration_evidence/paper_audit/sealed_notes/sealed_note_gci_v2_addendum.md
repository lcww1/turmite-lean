# Sealed note, addendum 2 (orchestrating session) — written while the subagent is still in Phase A

Further reading of my own since the frozen v1 (fetched copies): `LLRR-joint-dyadic-37/proof/MomentCount.lean`
(header, `score`, the statements of `second_moment` and `cofinal`), `…/Collision.lean` and `…/RepeatView.lean` in
full, `LLRR-joint-dyadic-34/proof/DurationBounds.lean` lines 60–100, declaration lines of
`LLRR-credit-carry-20261121/proof/ApexCarry.lean`, the reports of `LLRR-tour-tightness-20261121` and
`LLRR-credit-carry-20261121` in full; and, on the M2 side, the elaborated statements of `returns_even_cell_raised`,
`returns_changed_even_cell`, `not_later_return_of_changed_odd`, `W_returnTime_visited`, `collision_change_data`
from the committed listing `docs/m6_stage13_reachability_exclusion_evidence/theorem_statements.txt`.

A1. `MomentCount.cofinal` concludes exactly two things from its concentration premise: the failure-frequency
    bound on arbitrarily late bands, and `∀ t, ∃ k, t ≤ k ∧ strong k`. So the newest package's formal endpoint IS
    cofinal `strong k`; v1's S3 stands.
A2. The ceiling half of `DyadicMoment.upper` is not part of `strong`: it comes from
    `DurationBounds.higher_from_durations`, whose two hypotheses are duration inequalities to be measured or
    proved separately. So even "common cut ⇒ suffix bounds" needs a further premise per active tier.
A3. No fetched Lean file states a theorem whose hypotheses are a tour-index tail predicate (`strong`, `suffixAt`,
    `BudgetAt`, `Tight`) and whose conclusion mentions `H4`, `H8`, `zeroWork`, `zeroGap` or `Z` (grep over the 475
    fetched files; the only file naming both families is ApexCarry.lean, where they are unrelated). v1's
    "missing link" stands.
A4. The tour-tightness report itself says tightness along a cofinal sequence "remains open" and describes the
    log-charge route as a sufficient condition for tightness, with a consequence for "the earlier fixed-band
    growth question" — an upper bound on √area by a count of medium-length tours, not a time-versus-area bound.
A5. NEW relative to v1 — route A has already been narrowed on the M5 (credit-carry package, outside the
    commission's list of relevant packages but pinned by the dyadic proofs): tours whose selected apex departure
    is the first or second departure at its cell ("root" tours) number at most the area and cost at most 2A² in
    total, unconditionally (`root_count`, `root_work`); every other tour has a unique sponsor
    (`sponsor_exists/unique/injective`, `parent_order`, `basin_finite`); and Lean proves the quadratic bound
    EQUIVALENT to a quadratic bound on the cumulative duration of sponsored zero-gain tours
    (`from_sponsored`, `quadratic_iff_sponsored`), plus the supply bound `contour_stock`/`stock_before_hit`
    (deposits D(n) ≤ 2n(n−1)). So the weakest missing statement for route A, as the M5's own results stand, is
    ∃ C, ∀ N, sponsoredZero N ≤ C·(mass N)² — equivalent to the target, not a consequence of anything proved.
    I must check these statements in ApexCarry.lean before the report cites them (I have read only its
    declaration lines and the package report).
A6. The collision theorem: `View` is a per-tour record (duration, four grid heights, the repeated-site pairs
    with flags); `no_exact_decoder : ¬∃ f : View → Int, ∀ i, f (actual i) = R i 1` and `bracket_width` (any sound
    pair of bounds on that View is at least 24 apart on `shared`). Its index i is a TOUR index and its subject
    the signed repeat current of one tour's tier-three window. It states nothing about `BlankReturnDataEq`.
A7. M2 chronology: `returns_even_cell_raised` needs equal rotor fields at two return indices i < j of the SAME
    block-aligned start and yields a cell raised by exactly one that was even at i. For §5 the question to put
    to the M5 material is whether any of its "same record, different outcome" pairs are pairs of returns with
    equal rotor fields; the growth-strategies witness (steps 26,464 and 26,480) changes symbols 0 ↔ 2 at four
    cells, i.e. by two, which keeps every rotor (symbol parity) — so there the M2 theorem APPLIES and demands a
    cell raised by exactly one between the two returns; the reported change set (only 0 ↔ 2 exchanges) would
    then contradict it unless the two returns are not both returns of the M2's return sequence with i < j in
    the sense required, or the report's "only changes" refers to something else. This is a concrete point to
    check carefully, not a conclusion: four zero-gain tours separate the two returns, and a 0 → 2 change is
    two increments; I may be misreading which fields are compared.
