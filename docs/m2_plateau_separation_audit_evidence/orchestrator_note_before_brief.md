# Orchestrator's own note (plateau separation audit) — written before the subagent was briefed

Basis: the commission; statements I read directly at the baseline (NOT full proofs): `AdmissibleChange`
(AdmissibleChange.lean:63, its six fields), `changeMask`, `changedField`; `stageRecord` (StageRecord.lean:35, ten
fields) and `StoredArcState` (StoredArcs.lean:248); `blank_returns_classification` (ReflectionReturns.lean:162);
`corner_avoidance` (CornerAvoidance.lean:87); the statements of `returns_even_cell_raised`,
`returns_changed_even_cell`, `not_later_return_of_changed_odd` (ReturnChronology.lean:43, 65, 74) as grep showed
them; `stageRecord_toggle` (ComponentToggle.lean:407, statement only); the plateau modules (read in full in the
previous milestone). NOT read by me: `extremal_single_visit`, `returns_label_separation`, the anchor and recovery
modules, `ObsPi`/`ObsN`, the proofs. Everything below is paper reasoning to be tested against the subagent's pass.

## The target, as I understand it
For odd i < j in one run [a_m, b_m] with equal rotor fields: stageRecord σ_i V_i ≠ stageRecord σ_j V_j. Inside one
run V_i = V_j = D_m (plateau_correspondence, positive returns), so the target is exactly "no distinct odd pair in a
run satisfies BlankReturnDataEq"; conversely any distinct odd pair with BlankReturnDataEq lies in one run
(odd_collision_same_plateau). Hence: target for all m ≥ 1 ⇔ OddBlankReturnDataInjective ⇔ (reviewed) DeterminedByData.
Odd returns are positive, so the zero return never enters; i < j is without loss by symmetry of the relation. This
is a reduction, not progress.

## What equal data already force (reviewed)
`blank_returns_classification`: for odd i, j with equal V, equal rotors and equal records, δ = hist_i + hist_j is an
`AdmissibleChange` of (σ_i, V_i) and σ_j = changedField σ_i δ = bit 0 toggled exactly on changeMask δ. The six
fields: δ consistent across edges; constant along the arcs of tiling σ_i; ZERO on every half-edge of every
unvisited cell, of every cell of GammaCell σ_i (lap i), of GammaCell (lapSymbols σ_i) (lap i+1) and of
CompanionCell (lapSymbols σ_i). So under equal data NO changed cell lies on lap i, on lap i+1, on a companion
attached by lap i+1, or outside V. Also δ is reflection-invariant and vanishes on components meeting the mirror line.

## The chronological witness against those zero sets (my paper deduction — to be checked)
Witness: x with parity σ_i x = 0 and σ_j x = σ_i x + 1, departed exactly once in [T_i, T_j) (the "stronger interval
theorem" — I have not read which declaration states the exact count). x is changed, so by the zero sets
x ∉ GammaCell σ_i ∪ GammaCell (lapSymbols σ_i) ∪ CompanionCell (lapSymbols σ_i), and x ∈ V. The interval is the
concatenation of laps i, …, j−1; the cells departed in laps i and i+1 are GammaCell σ_i and GammaCell
(lapSymbols σ_i). Hence the single departure of x happens in a lap k with i+2 ≤ k ≤ j−1. Consequences:
- j ≥ i+3, hence (both odd) j ≥ i+4: CONSECUTIVE odd returns never have equal data. (Even without the witness: for
  j = i+2 every changed cell would lie on lap i or lap i+1, where δ = 0, so σ_j = σ_i, against
  `returns_changed_even_cell`.) Is this already a reviewed statement? I do not know of one; check.
- For a general pair nothing contradicts: lap k ≥ i+2 may visit cells off the first two laps.
- x is not a corner of V: corners of V are not visited at all in [T_i, T_j) (`corner_avoidance`). A corner of the
  interval's footprint is not a corner of V, and I see no way to iterate.
- The futures agree for a while: tiling σ_{j+2} = tiling σ_{i+2} (symbols agree on laps i, i+1), so laps
  j, j+1, j+2 run on the same curves as i, i+1, i+2; divergence can start at lap i+3. No contradiction.

## Where the route stops (my expectation: outcome C, possibly with a small B)
To get a record difference from the witness one needs a changed cell inside the record's observed set — lap i, lap
i+1, the attached companions, or the exact Π-domain. Equal data say precisely that the changed set avoids them. So
the first unsupported implication is: "some changed cell of the interval lies in GammaCell σ_i ∪ GammaCell
(lapSymbols σ_i) ∪ CompanionCell (lapSymbols σ_i)" (or in whatever larger set the record really observes — to be
fixed from ObsPi/ObsN). The witness only says its lap is ≥ i+2. This is the earlier obstruction again: an
admissible change supported on anchor-free components leaves the record unchanged (`stageRecord_toggle`); the
stage-k residual analyses and the stage-13 reachability exclusion are about exactly this, and they classify no
general collision.

## What the plateau clock adds
Only: (i) the identification of the run — every return k with a_m ≤ k ≤ b_m has V_k = D_m, so EVERY intermediate
return of a candidate pair shares the visited set (not only the endpoints), all laps i..j−1 stay inside D_m, and no
cell is discovered; (ii) the exponential duration bound. Neither localises the witness relative to laps i, i+1.
Equal V at intermediate returns does not give equal rotors there, so `corner_avoidance` and the classification do
not apply to intermediate pairs. A polynomial bound on the run would not help either.

## What would be genuinely different
A statement about the LAST laps before T_j (a backward analogue of the zero sets: the record at j stores laps j,
j+1, not j−1, j−2), or a conserved quantity of the interval that the changed set must respect (the changed set is a
union of whole tiling components closed under reflection; each changed cell has departure count ≡ 1 or 3 mod 4;
every cell of laps i and i+1 has departure count ≡ 0 mod 4 over the interval). The second gives a concrete,
checkable-on-paper constraint: every cell of lap i is departed again later, 3 more times if once in lap i, 2 more
(mod 4) if twice. Whether these counting constraints can be contradicted inside a fixed footprint is the real
question; I do not see a proof.
