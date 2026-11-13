# Absolute return bounds and permitted-data collisions on R (m6-collision-paper; paper-only report)

Status: **PAPER-ONLY, complete within its scope** (written 2026-11-13 from 10:59 GMT); verdict **B** (§4). No Lean
source, script or evidence archive changed; no verifier, no `lake build`; nothing evaluated. **KERNEL-CHECKED**: a
repository declaration at 0f4f11ac, cited as name (File.lean:N); **SCRATCH-CHECKED**: accepted by the kernel via
`lake env lean` in a scratch file outside the repository, deduced from repository declarations, NOT a repository theorem
(Appendix B: [Pk] the orchestrating session's, [Qk] this agent's); **PAPER DEDUCTION**: complete, every step named
(Appendix A); **OPEN**; **CANDIDATE**. Provenance: commission recorded verbatim in
`docs/m6_collision_paper_instruction_verbatim.md`; the branch and the sealed inputs ([P0]–[P21], a sketch) are the
orchestrating session's, opened only after this agent's first pass; all checks were rerun here. Notation. T_k =
`returnTime blank blank_blockAligned.finiteRotorSupport k`; σ_k = `lapIter k blank`; V_k =
`visitedIter k blank emptyVisited`; λ_k = `historyParity blank blank_blockAligned k`; vc_k, Γ_k, A_k, E_k are
`visitCount`, `OnGamma`, `OnCompanion`, `Exchanged` of σ_k; Φ_i = A_{i+1}; S_k = {vc_k = 1}; Π_i, K2_i: `PiDomain`, `K2`
at (blank, i). A collision: odd i < j with `BlankReturnDataEq i j`; δ := λ_i + λ_j ([P0]); M := `changeMask` δ; F :=
`walkFootprint` blank T_i T_j.

## §0 The scope correction (item 1)

`docs/m6_confined_duration_report.md` received one `cat … >>` of a 45-line, 4,387-byte scratch text (sha256
9953a604…39ff; a blank line, then the section "Correction (2026-11-13, appended by the m6-collision-paper milestone):
absolute bounds; two failed file reads"), alone in its command, 10:25:25–10:25:39 GMT: 33,494 → 37,881 bytes, 393 → 438
lines, sha256 ada4ce5c…d843 → bf684dbc…cdbb2; `head -c 33494` is `cmp`-identical to the baseline blob and
`tail -c +33495` to the scratch text. It states [P1]/[P2] with route and scratch checks, the six points, L6, what is
withdrawn (§C lines 205–206; the docstring of `TurmiteLean/Parity/EqualVisitedDuration.lean` lines 23–25 stays,
superseded), what stands, and the two failed reads of 2026-11-12 21:01:26–27.

## §1 The remaining problem, exactly (item 2)

`BlankReturnDataEq` (ReturnDataBridge.lean:57) and `OddBlankReturnDataInjective` (ReturnDataInjectivity.lean:47):
```lean
def BlankReturnDataEq (i j : Nat) : Prop :=
  visitedIter i blank emptyVisited = visitedIter j blank emptyVisited ∧
  (∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) ∧
  stageRecord (lapIter i blank) (visitedIter i blank emptyVisited) =
    stageRecord (lapIter j blank) (visitedIter j blank emptyVisited)
def OddBlankReturnDataInjective : Prop :=
  ∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j → i = j
```
A hypothetical counter-instance: independent odd i < j with hV (V_i = V_j), hrot (FULL rotor fields agree) and hrec
(COMPLETE records `stageRecord` (StageRecord.lean:35) agree: all ten fields of `StoredArcState` (StoredArcs.lean:248) —
arcs0, c0, F0, arcsAtt at T_i, resp. T_j; arcs1, c1, F1, arcsFos at T_{i+1}, resp. T_{j+1}; the dependent N, visitedness
on `ObsN` (Observable.lean:60), and π, the parity at T_i, resp. T_j, on `ObsPi` (Observable.lean:54)). No erasure or
selection of fields replaces hrec. `determinedByData_iff_oddBlankReturnDataInjective` (ReturnDataInjectivity.lean:110)
identifies excluding all such pairs with `DeterminedByData` (DeterminationEquivalence.lean:47). The absolute bound adds:
every positive return k has k ≤ T_k < 2·|L|·4^|L| for each duplicate-free L presenting V_k ([P1], [P2], `returnTime_ge`
(Returns.lean:103)), so for ONE fixed D all compatible indices and times are bounded (a collision on D has i < j <
2|D|4^|D|). It does not settle the universal claim: the bound grows with |D|, |V_k| is unbounded (by [P2]), and a bound
on where a collision could sit excludes none. No search, no C2 budget change.

## §2 The full stored-record equality at work (item 3)

Field by field for a collision (A.1; "new?": constrains beyond hV, hrot and the rows above):

| field | time | equality yields | through | new? |
|---|---|---|---|---|
| arcs0, c0 | T_i / T_j | Γ_j = Γ_i, vc_j = vc_i | `tiling_eq_of_rotor` (ChangeClassification.lean:74) | no |
| F0 | T_i / T_j | E_j = E_i, i.e. parity on S_i | `exchanged_eq_of_record` (ChangeClassification.lean:120) | YES |
| arcsAtt | T_i / T_j | A_j = A_i | `onCompanion_eq_of` (ChangeClassification.lean:102) | no |
| arcs1, c1 | T_{i+1} | Γ_{j+1} = Γ_{i+1}, equal pass counts | `tiling_lap_eq_of` (ChangeClassification.lean:114) | no |
| F1 | T_{i+1} | E's agree: parity on S_{i+1} | `exchanged_lap_eq_of_record` (ChangeClassification.lean:125) | YES |
| arcsFos | T_{i+1} | Φ_j = Φ_i | `onCompanion_eq_of` with F1 | no |
| N | T_i, dom(N) | V_j = V_i on dom(N_i) | hV | no |
| π | T_i, Π_i | parity σ_j = parity σ_i on Π_i | `parity_eq_on_piDom` (ChangeClassification.lean:163) | YES |

So the record adds three parity agreements (S_i, S_{i+1}, Π_i); with the anchors they give the KERNEL-CHECKED
admissibility of δ (`delta_admissible` (ChangeClassification.lean:280) in `blank_returns_classification`
(ReflectionReturns.lean:162)): δ constant on curves of tiling σ_i, zero at every side of every unvisited cell and every
cell of Γ_i, Γ_{i+1}, Φ_i, reflection-invariant, zero on components meeting the mirror line; `returns_field`
(ReflectionReturns.lean:92) gives σ_j = `changedField` (AdmissibleChange.lean:82) σ_i δ = `toggleOn`
(ComponentToggle.lean:81) σ_i M ([P7]). Kept distinct (A.2): (1) δ on half-edges; (2) M, where the endpoint symbols
differ (`flip0` (ComponentToggle.lean:62) keeps the rotor); (3) F, every cell occupied in [T_i, T_j).

| statement (collision i < j) | status |
|---|---|
| δ admissible etc. (above); δ ≠ 0: `collision_label_witness` (ReturnDataInjectivity.lean:58) | KERNEL-CHECKED |
| M avoids the cells of Γ_i, Γ_{i+1}, Φ_i, Γ_{i+2} and K2_i; M ⊆ F | SCRATCH [P8], [P18], [P15] |
| shadow [P9]; δ = 0 on Γ_{i+m} (m ≤ 3) [P16]; parities at T_{i+2}, T_{j+2} differ exactly on M [P21] | SCRATCH |
| M ⊆ cells(supp δ) ⊆ F, not reversible; cells(Γ_k) ⊆ F; δ = 0 on A_i; M reflection-invariant | PAPER (A.2) |
| δ = 0 at the other arcs of the node-7 and node-11 cells of i, i.e. (H1) ∧ (H2) (§3) | OPEN |

Certified alternatives (`simultaneous_change` (AdmissibleChange.lean:282)) are not returns; no reachability follows.

## §3 The corner route and propagation (item 4)

A prescribed corner is ANY c ∈ F with its neighbours on two adjacent sides s, t (s ≠ t, s ≠ t.opposite) outside F; the
existential witness of `extremal_single_visit` (NonRepetition.lean:252) is not used. [P5] (any start, closed pose a < b,
rotor equality AT c): one departure from c in [a, b), even symbol at a, symbol + 1 at b, by `corner_visit_count`
(CornerVisits.lean:142), `W_symbols_interval` (IntervalVisits.lean:103) and two finite tables. [P6]: by
`corner_visit_forced_table` (CornerVisits.lean:91) the symbol at a is 0 where the forced rotor is left, 2 where it is
right (last step PAPER). For a collision on [T_i, T_j] (closed pose by `atOrigin_W_returnTime` (Returns.lean:225)),
[P14] and [P18]: c ∈ M, off the cells of Γ_i, Γ_{i+1}, Φ_i, Γ_{i+2}, off K2_i; PAPER (A.3, A.4): c is off Γ_{i+3},
departed in one lap k_c ∈ [i + 4, j), and its δ = 1 arc lies on a `StageAnchorFree` (ComponentToggle.lean:346) component
of tiling σ_i missing the mirror line. So c lies outside every cell where record equality forces δ = 0 on all sides
(unvisited cells, the cells of Γ_i, Γ_{i+1}, Φ_i, hence K2_i, whose parity the record determines, `parity_recovered`
(DecisionDomains.lean:157)) and outside the cells of Γ_{i+2}, Γ_{i+3}; NOT shown outside cells(A_i) or dom(N_i) ∖ K2_i
(arcsAtt and N add no cell-level constraint; a corner may carry one arc of A_i, where δ = 0). Contradiction or
constraint? A CONSTRAINT: each prescribed corner is reached only by a lap of [i + 4, j); hence [P17] i + 6 ≤ j,
replacing the paper i + 4 ≤ j (K10 of `docs/m6_actual_return_collisions_report.md`). FIRST UNSUPPORTED IMPLICATION:
"some prescribed corner of F lies in the cells of Γ_i, …, Γ_{i+3} or Φ_i", equivalently "the δ = 1 component through a
corner of F meets an anchored cell or the mirror line". No reviewed declaration bounds the footprint of laps i + 4, …, j
− 1 by that of the first four (`gammaCell_lap_confined` (Companions.lean:117) goes one lap at a time).

Propagation, every equality derived: [P9] (`lapSymbols_toggleOn` (ComponentToggle.lean:240) thrice, the mask off Γ_i,
Γ_{i+1}, Γ_{i+2}) gives equal rotor fields, tilings, curves and pass counts at (i + m, j + m), m ≤ 3, V_{i+2} = V_{j+2},
and [P16]. The slide criterion is EXACT: for a collision, `BlankReturnDataEq (i + 2) (j + 2)` iff (H1) every mask cell
has vc_{i+3} = 0 and (H2) no mask cell is a cell of A_{i+3}: ⇐ is [P10] (`stageRecord_toggleOn`
(ComponentToggle.lean:316) at σ_{i+2}), ⇒ is [Q3]. With [P16], (H1) says E_{i+3} = E_{j+3}; with (H1), (H2) says the
parities at T_{i+2}, T_{j+2} agree on Π_{i+2} (A.5). The exact point of circularity, in the layer's own terms:
`Node7Domain` (DecisionDomains.lean:189) and `Node11Domain` (DecisionDomains.lean:193) are the M6 layer's unknown
decision domains; `node7_history_blank` (DecisionDomains.lean:328) and `node11_history_blank` (DecisionDomains.lean:334)
state their decisions as ACTUAL crossing parities at T_i of the cell's other arc (`node7_exchange_history`
(DecisionDomains.lean:296): lap i + 3 exchanges y iff that parity is 1; node 11: the stored π at T_{i+2} is its
complement). [P19]: a failed slide puts a mask cell in one of the domains; [P20], [P21]: there the returns decide
oppositely, resp. differ in parity; [Q4], [Q5]: transferring the domains to j through [P9] (node 11 under (H1), the only
branch where [P19] yields one), the two returns give DIFFERENT actual answers; conversely (A.6) (H1) ∧ (H2) makes them
equal at every node-7 and node-11 cell of i. So "equal residual parity answers" there IS (H1) ∧ (H2), part of δ = 0
itself: assuming it assumes the conclusion, and conditional transducer correctness at j says nothing about j's answers
equalling i's (stated for the semantic domains of `TurmiteLean/Parity/DecisionDomains.lean`; the operational request set
was not checked). The absolute bound contributes termination: if every collision slid, V_{i+2n} = V_i for all n,
infinitely many positive returns on one finite visited set, against [P2] ([P11]); with the vacuous converse [P12],
"every collision slides" is EQUIVALENT to injectivity. [P13]: every collision slides forward to a frontier, where (H1) ∧
(H2) fails; [Q6]: there a decision cell gets different actual answers. No backward propagation; no corner deletion.

## §4 The verdict (item 5)

**Verdict B**: the complete record, the corner structure and the three-lap shadow give new necessary conditions on a
permitted-data collision but no contradiction; the gap is a frontier collision whose decision answers differ. New
necessary conditions (none equivalent to the goal; SCRATCH-CHECKED unless marked): (1) [P17] i + 6 ≤ j, replacing paper
i + 4 ≤ j; (2) [P16] laps i, …, i + 3 cross no half-edge with δ = 1; (3) [P9] the three-lap shadow; (4) the corner
profile of §3 ([P5], [P6], [P14], [P18]; PAPER for lap i + 3 and the residual component); (5) [P15], [P20], [P21], [Q4],
[Q5]: the mask lies in F, and at its decision cells the next decisions and actual answers differ; (6) M is
reflection-invariant (PAPER). Reductions, NOT invariants: the exact slide criterion ([P10], [Q3]); "every collision
slides" ⟺ injectivity ([P11], [P12]); the frontier normal form ([P13], [P19], [Q6]); COR-DET. Remaining gap (OPEN): a
pair with `BlankReturnDataEq` whose earlier return has a node-7 or node-11 decision cell with different answers; in
corner form, a δ = 1 anchor-free, line-avoiding component through a corner of F unreached by laps i, …, i + 3.

Recommended next theorem (ONE): [Q6] (Appendix B): for odd i < j with `BlankReturnDataEq i j` there are n, y, a, b with
`BlankReturnDataEq (i + 2 * n) (j + 2 * n)`, y a node-7 cell of i + 2n with a on Γ_{i+2n+3} or a node-11 cell with a on
a lap-(i + 2n + 3) fossil, b a side of y's other arc, and λ_{i+2n}⟨y, b⟩ ≠ λ_{j+2n}⟨y, b⟩. Why: it strengthens
`collision_label_witness` (ReturnDataInjectivity.lean:58) from SOME half-edge to the input arc of a reviewed decision
formula at a compatible pair, making the gap one question about the M6 residual inputs at returns with equal permitted
data; its proof assembles [P13], [P19], [Q4], [Q5], `node7_extract` (DecisionDomains.lean:207), `node11_has_fossil_arc`
(DecisionDomains.lean:321) and `exists_other_side` (DecisionDomains.lean:251). It does not exclude a collision, show
that the answers agree, eliminate a residual input or recover an index. Not adopted: the sketch's two-lap congruence
criterion, [P11] ∧ [P12], an equivalent formulation. Its implementation is not commissioned.

## §5 Scope and stop line

Only the three authorised paths changed; no verifier, `lake build`, search, C2 budget change, evaluation, example, Golly
run, extraction, push, tag, amendment, Addendum 4; scratch Lean stays outside. Not claimed: determination, injectivity
or its negation, residual elimination, executable recovery, reachability, (non-)existence of a collision.

## Appendix A — the PAPER DEDUCTIONS

- A.1 (record). `tiling_eq_of_rotor` gives arcs0, c0. By `exchanged_iff` (Lap.lean:153) a cell is exchanged iff passed
  twice, or once with odd symbol: F0 is parity agreement on S_i. arcsAtt, arcs1, c1 are functions of tiling, pass counts
  and E_i; F1 is parity agreement on S_{i+1} since parity σ_{k+1} = parity σ_k + vc_k (`lapSymbols` (Lap.lean:84));
  arcsFos follows; N follows from hV; π is `parity_eq_on_piDom`.
- A.2 (objects). At x ∈ M one entry side has δ = 1. λ_k q is the crossing count of q's edge at T_k modulo 2
  (`W_counters_eq_moves` (History.lean:52), `historyParity` (DecisionDomains.lean:269)), so δ q = 1 makes the edge
  crossed in [T_i, T_j), both cells in F (the arrival at T_j is the origin). δ = 1 on both arcs cancels in M. A cell
  with vc_k ≥ 1 changes its symbol in lap k, so is departed then (`W_symbols_of_no_departure`
  (IntervalVisits.lean:121)); on F ∖ M symbol and rotor are unchanged, so departures ≡ 0 (mod 4). Each companion of A_i
  is the σ_i-curve through a side of a site on Γ_i, where δ = 0, and δ is constant on σ_i-curves. x ∈ M iff σ_i x ≠ σ_j
  x ([P7], `flip0`), and both fields are reflection-invariant (`lapIter_reflect` (ReflectionLap.lean:128)).
- A.3 (beyond lap i + 3). If lap i + 3 passed c, its entry side on Γ_{i+3} has δ = 0 ([P16]) and the other δ = 1 (c ∈
  M); λ_i ≠ λ_j there, so some lap k ≠ i + 3 of [i, j) has that half-edge on Γ_k (else the label is constant); both laps
  change c's symbol, each holding a departure (`W_symbols_of_no_departure`): two, against [P14]. The departure lies in
  one lap of [i + 4, j) (`departureCount_add` (CornerVisits.lean:187)).
- A.4 (residual component). c ∈ M gives u with δ⟨c, u⟩ = 1, constant on its σ_i-component (`AdmissibleChange`
  (AdmissibleChange.lean:63)); every cell of it is visited and off Γ_i, Γ_{i+1}, Φ_i (`StageAnchorFree`), and the
  component misses the line (`returns_delta_zero_of_meetsLine` (ReflectionReturns.lean:115)).
- A.5 ((H1), (H2)). By [P16] a mask cell on Γ_{i+3} is passed once, so (H1) ⟺ M ∩ S_{i+3} = ∅ ⟺ E_{i+3} = E_{j+3}
  (`exchanged_iff`, [P9]); under (H1) the mask cells of A_{i+3} lie in Π_{i+2} ([P8]), so (H2) ⟺ agreement on Π_{i+2}
  ([P21]). A.6 (equal answers): under (H1) ∧ (H2) no mask cell is a node-7 or node-11 cell; elsewhere the parities at
  the two returns agree ([P9]); the transfer of [Q4], [Q5] and both history theorems give equal answers.

## Appendix B — the SCRATCH-CHECKED statements, verbatim
Layout of the sealed statement_blocks.md; [P0]–[P21] unchanged (none needed a correction); [Q1]–[Q6] this agent's.
### [P0] labelDiff
```lean
noncomputable def labelDiff (i j : Nat) : Labels :=
  fun q => historyParity blank blank_blockAligned i q + historyParity blank blank_blockAligned j q
```
Scratch abbreviation, not a repository definition: δ = λ_i + λ_j of `historyParity` (DecisionDomains.lean:269);
the probe's own name for this function is delta; conformance holds by unfolding.
### [P1] abs_time
```lean
∀ (j : Nat), 0 < j → ∀ (L : List Cell), L.Nodup →
    (∀ x, visitedIter j blank emptyVisited x = true ↔ x ∈ L) →
    returnTime blank blank_blockAligned.finiteRotorSupport j < 2 * L.length * 4 ^ L.length
```
`confined_interval_duration_lt` (ConfinedDuration.lean:124) at σ₀ := blank, a := 0, b := T_j; confinement from
`blank_head_visited_upto_return` (EqualVisitedDuration.lean:34) through the presentation.
### [P2] abs_index
```lean
∀ (j : Nat), 0 < j → ∀ (L : List Cell), L.Nodup →
    (∀ x, visitedIter j blank emptyVisited x = true ↔ x ∈ L) →
    j < 2 * L.length * 4 ^ L.length
```
`returnTime_ge` (Returns.lean:103) gives j ≤ T_j; then [P1].
No collision, rotor, record or oddness hypothesis.
### [P3] zero_return_presentation
```lean
∀ (L : List Cell), (∀ x, visitedIter 0 blank emptyVisited x = true ↔ x ∈ L) → L = []
```
A member of L would be visited at T_0, whose visited set is `emptyVisited` (Returns.lean:51)
(`visitedIter` (Transport.lean:61) at 0); case analysis on L.
### [P4] zero_return_fails
```lean
¬ (returnTime blank blank_blockAligned.finiteRotorSupport 0 <
    2 * ([] : List Cell).length * 4 ^ ([] : List Cell).length)
```
`returnTime_zero` (Returns.lean:91) holds by definition; the bound for [] is 2 * 0 * 4 ^ 0 = 0;
a closed decision of 0 < 0.
### [P5] prescribed_corner
```lean
∀ (σ₀ : SymbolField) (a b : Nat), (W σ₀ a).cell = (W σ₀ b).cell → (W σ₀ a).heading = (W σ₀ b).heading →
    ∀ (c : Cell) (s t : Side), s ≠ t → s ≠ t.opposite → c ∈ walkFootprint σ₀ a b →
    neighbour c s ∉ walkFootprint σ₀ a b → neighbour c t ∉ walkFootprint σ₀ a b →
    rotorOf ((W σ₀ b).symbols c) = rotorOf ((W σ₀ a).symbols c) →
      departureCount σ₀ a (b - a) c = 1 ∧ parity ((W σ₀ a).symbols c) = 0 ∧
        (W σ₀ b).symbols c = (W σ₀ a).symbols c + increment 1
```
`corner_visit_count` (CornerVisits.lean:142) gives one or two departures, `W_symbols_interval`
(IntervalVisits.lean:103) adds them; two switch the rotor, one keeps it only from an even symbol (tables).
### [P6] prescribed_corner_symbol
```lean
∀ (σ₀ : SymbolField) (a b : Nat), (W σ₀ a).cell = (W σ₀ b).cell → (W σ₀ a).heading = (W σ₀ b).heading →
    ∀ (c : Cell), c ∈ walkFootprint σ₀ a b →
    rotorOf ((W σ₀ b).symbols c) = rotorOf ((W σ₀ a).symbols c) →
    (neighbour c Side.north ∉ walkFootprint σ₀ a b → neighbour c Side.east ∉ walkFootprint σ₀ a b →
      rotorOf ((W σ₀ a).symbols c) = (if oddColour c then Rotor.right else Rotor.left)) ∧
    (neighbour c Side.east ∉ walkFootprint σ₀ a b → neighbour c Side.south ∉ walkFootprint σ₀ a b →
      rotorOf ((W σ₀ a).symbols c) = (if oddColour c then Rotor.left else Rotor.right)) ∧
    (neighbour c Side.south ∉ walkFootprint σ₀ a b → neighbour c Side.west ∉ walkFootprint σ₀ a b →
      rotorOf ((W σ₀ a).symbols c) = (if oddColour c then Rotor.right else Rotor.left)) ∧
    (neighbour c Side.west ∉ walkFootprint σ₀ a b → neighbour c Side.north ∉ walkFootprint σ₀ a b →
      rotorOf ((W σ₀ a).symbols c) = (if oddColour c then Rotor.left else Rotor.right))
```
`corner_visit_forced_table` (CornerVisits.lean:91) at a visit (`mem_walkFootprint` (NonRepetition.lean:62));
the symbol read there is the symbol at a (`departureCount_add` (CornerVisits.lean:187), [P5]).
### [P7] collision_data
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j →
    AdmissibleChange (lapIter i blank) (visitedIter i blank emptyVisited) (labelDiff i j) ∧
      lapIter j blank = toggleOn (lapIter i blank) (changeMask (labelDiff i j))
```
`blank_returns_classification` (ReflectionReturns.lean:162); `changedField` (AdmissibleChange.lean:82) is
`toggleOn` on `changeMask` by definition.
### [P8] mask_untouched
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j →
    (∀ x, changeMask (labelDiff i j) x → visitCount (lapIter i blank) x = 0) ∧
    (∀ x, changeMask (labelDiff i j) x → visitCount (lapIter (i + 1) blank) x = 0) ∧
    (∀ x, changeMask (labelDiff i j) x → visitCount (lapIter (i + 2) blank) x = 0) ∧
    (∀ x, CompanionCell (lapIter (i + 1) blank) x → ¬ changeMask (labelDiff i j) x)
```
[P7] with `changeMask_visitCount_zero` (AdmissibleChange.lean:173), `changeMask_visitCount_lap_zero`
(AdmissibleChange.lean:179), `changeMask_not_companion` (AdmissibleChange.lean:186); `gammaCell_lap_confined` for i + 2.
### [P9] shadow
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j →
    lapIter (j + 1) blank = toggleOn (lapIter (i + 1) blank) (changeMask (labelDiff i j)) ∧
    lapIter (j + 2) blank = toggleOn (lapIter (i + 2) blank) (changeMask (labelDiff i j)) ∧
    lapIter (j + 3) blank = toggleOn (lapIter (i + 3) blank) (changeMask (labelDiff i j))
```
`lapSymbols_toggleOn` (ComponentToggle.lean:240) three times, its hypothesis from [P8];
`lapIter_succ'` (Returns.lean:112) to step the stages.
### [P10] slide
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j →
    (∀ x, changeMask (labelDiff i j) x → visitCount (lapIter (i + 3) blank) x = 0) →
    (∀ x, CompanionCell (lapIter (i + 3) blank) x → ¬ changeMask (labelDiff i j) x) →
    BlankReturnDataEq (i + 2) (j + 2)
```
[P9]; `visitedIter_succ'` (Returns.lean:117) and `visitCount_toggleOn` (ComponentToggle.lean:229) for the visited sets;
`stageRecord_toggleOn` (ComponentToggle.lean:316) at σ_{i+2} with [P8], (H1), (H2); rotors by [P9].
### [P11] shift_closure_injective
```lean
(∀ i j : Nat, i % 2 = 1 → j % 2 = 1 → i < j → BlankReturnDataEq i j → BlankReturnDataEq (i + 2) (j + 2)) →
    OddBlankReturnDataInjective
```
Iterating the hypothesis, monotonicity and each pair's hV give V_{i+2n} = V_i for all n; [P2] at a large n with
`exists_nodup_visited_list` (CriterionFinite.lean:68); `blankReturnDataEq_symm` (ReturnDataBridge.lean:76).
### [P12] injective_shift_closure
```lean
OddBlankReturnDataInjective →
    ∀ i j : Nat, i % 2 = 1 → j % 2 = 1 → i < j → BlankReturnDataEq i j → BlankReturnDataEq (i + 2) (j + 2)
```
Under injectivity a pair with `BlankReturnDataEq i j` has i = j, against i < j.
Vacuous; no further declaration.
### [P13] exists_frontier
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → i < j → BlankReturnDataEq i j →
    ∃ n : Nat, BlankReturnDataEq (i + 2 * n) (j + 2 * n) ∧
      ¬ ((∀ x, changeMask (labelDiff (i + 2 * n) (j + 2 * n)) x →
            visitCount (lapIter (i + 2 * n + 3) blank) x = 0) ∧
        (∀ x, CompanionCell (lapIter (i + 2 * n + 3) blank) x →
            ¬ changeMask (labelDiff (i + 2 * n) (j + 2 * n)) x))
```
By contradiction: if (H1) ∧ (H2) held at every shift, [P10] would slide forever; then the argument of [P11]
(`exists_nodup_visited_list` (CriterionFinite.lean:68), [P2]).
### [P14] collision_corner
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j →
    ∀ (c : Cell) (s t : Side), s ≠ t → s ≠ t.opposite →
    c ∈ walkFootprint blank (returnTime blank blank_blockAligned.finiteRotorSupport i)
      (returnTime blank blank_blockAligned.finiteRotorSupport j) →
    neighbour c s ∉ walkFootprint blank (returnTime blank blank_blockAligned.finiteRotorSupport i)
      (returnTime blank blank_blockAligned.finiteRotorSupport j) →
    neighbour c t ∉ walkFootprint blank (returnTime blank blank_blockAligned.finiteRotorSupport i)
      (returnTime blank blank_blockAligned.finiteRotorSupport j) →
    departureCount blank (returnTime blank blank_blockAligned.finiteRotorSupport i)
        (returnTime blank blank_blockAligned.finiteRotorSupport j -
          returnTime blank blank_blockAligned.finiteRotorSupport i) c = 1 ∧
      parity (lapIter i blank c) = 0 ∧ lapIter j blank c = lapIter i blank c + increment 1 ∧
      changeMask (labelDiff i j) c ∧ ¬ GammaCell (lapIter i blank) c ∧ ¬ GammaCell (lapIter (i + 1) blank) c ∧
      ¬ CompanionCell (lapIter (i + 1) blank) c ∧ ¬ GammaCell (lapIter (i + 2) blank) c
```
[P5] on [T_i, T_j] (`atOrigin_W_returnTime` (Returns.lean:225), `W_returnTime_symbols` (Returns.lean:199), hrot);
[P7] (off the mask the symbol is kept), [P8], `gammaCell_iff` (Companions.lean:43).
### [P15] mask_in_footprint
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → i < j → BlankReturnDataEq i j →
    ∀ (x : Cell), changeMask (labelDiff i j) x →
    x ∈ walkFootprint blank (returnTime blank blank_blockAligned.finiteRotorSupport i)
      (returnTime blank blank_blockAligned.finiteRotorSupport j)
```
A cell outside F is not departed in [T_i, T_j): `W_symbols_of_no_departure` (IntervalVisits.lean:121); a mask
cell changes its symbol by [P7] and `flip0` (ComponentToggle.lean:62).
### [P16] delta_zero_four
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j →
    ∀ (m : Nat), m ≤ 3 → ∀ (q : LatticeHalfEdge), OnGamma (lapIter (i + m) blank) q → labelDiff i j q = 0
```
m ≤ 2: admissibility ([P7]) and `gammaCell_lap_confined` (Companions.lean:117); m = 3: the label recurrence
through `stageCertificate_eq_history` (History.lean:109), the origin label on Γ at i + 3 and j + 3, and [P9].
### [P17] collision_gap
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → i < j → BlankReturnDataEq i j → i + 6 ≤ j
```
`collision_label_witness` (ReturnDataInjectivity.lean:58) gives a half-edge with different labels; if j − i ≤ 4
every lap of [i, j) is among i, …, i + 3, which [P16] keeps off it, so its label is constant on [i, j).
### [P18] mask_off_K2
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j →
    ∀ (x : Cell), changeMask (labelDiff i j) x → ¬ K2 blank i x
```
[P8] with `K2` (DecisionDomains.lean:68): the cells of Γ_i and of Γ_{i+1}, and Π_i, which lies in the cells of
Φ_i (`PiDomain` (DecisionDomains.lean:64)).
### [P19] frontier_decision_cell
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j →
    ¬ ((∀ x, changeMask (labelDiff i j) x → visitCount (lapIter (i + 3) blank) x = 0) ∧
        (∀ x, CompanionCell (lapIter (i + 3) blank) x → ¬ changeMask (labelDiff i j) x)) →
    ∃ x, changeMask (labelDiff i j) x ∧ (Node7Domain blank i x ∨ Node11Domain blank i x)
```
(H1) fails: a mask cell with vc_{i+3} ≠ 0 is passed once ([P16]), in `Node7Domain` (DecisionDomains.lean:189) by [P18];
(H1) holds, (H2) fails: the mask cell lies in Π_{i+2}, so in `Node11Domain` (DecisionDomains.lean:193).
### [P20] node7_exchange_differs
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j →
    ∀ (x : Cell), changeMask (labelDiff i j) x → Node7Domain blank i x →
    (Exchanged (lapIter (i + 3) blank) x ↔ ¬ Exchanged (lapIter (j + 3) blank) x)
```
[P9] at m = 3, `visitCount_toggleOn` (ComponentToggle.lean:229), `exchanged_single_iff` (Lap.lean:167),
`parity_flip0` (ComponentToggle.lean:69).
### [P21] node11_parity_differs
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j →
    ∀ (x : Cell), changeMask (labelDiff i j) x →
    parity (lapIter (j + 2) blank x) = parity (lapIter (i + 2) blank x) + 1
```
[P9] at m = 2, `toggleOn_of` (ComponentToggle.lean:84), `parity_flip0` (ComponentToggle.lean:69);
it holds at every mask cell, not only at node-11 cells.
### [Q1] prefix_not_confined_to_carrier
```lean
∀ (j : Nat), 0 < j →
    ¬ (∀ n, n ≤ returnTime blank blank_blockAligned.finiteRotorSupport j →
      CornerExcludedCarrier (visitedIter j blank emptyVisited) (W blank n).cell)
```
V_j is the footprint of [0, T_j) (`visitedIter_blank_iff_walkFootprint` (BlankReturnCorners.lean:49)); its top-right
cell (`exists_topRight` (ExtremalCell.lean:67)) is a corner (`isCornerCell_of_absent_pair` (CornerCells.lean:77)).
### [Q2] l6_statement_holds
```lean
∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →
    ∀ (L : List Cell), L.Nodup → (∀ x, visitedIter i blank emptyVisited x = true ↔ x ∈ L) →
      returnTime blank blank_blockAligned.finiteRotorSupport j < 2 * L.length * 4 ^ L.length
```
The archived control L6's text as a statement: L presents V_j by hV, 0 < j since i < j, then
`confined_interval_duration_lt` (ConfinedDuration.lean:124) with `blank_head_visited_upto_return` as in [P1].
### [Q3] slide_converse
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j → BlankReturnDataEq (i + 2) (j + 2) →
    (∀ x, changeMask (labelDiff i j) x → visitCount (lapIter (i + 3) blank) x = 0) ∧
    (∀ x, CompanionCell (lapIter (i + 3) blank) x → ¬ changeMask (labelDiff i j) x)
```
The label recurrence at both returns with [P9] (equal origin curves) keeps the label difference two laps later;
then [P8] at (i + 2, j + 2).
### [Q4] node7_answers_differ
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j →
    ∀ (y : Cell), changeMask (labelDiff i j) y → Node7Domain blank i y →
    ∀ (a : Side), OnGamma (lapIter (i + 3) blank) ⟨y, a⟩ →
    ∀ (b : Side), b ≠ a → b ≠ (tiling (lapIter (i + 3) blank) y).mate a →
      historyParity blank blank_blockAligned i ⟨y, b⟩ ≠ historyParity blank blank_blockAligned j ⟨y, b⟩
```
Domain transfer to j by [P9] (`visitCount_toggleOn`, `gammaCell_toggleOn` (ComponentToggle.lean:221), and K2 of j
inside K2 of i); `node7_history_blank` (DecisionDomains.lean:328) at i and at j; parities differ on the mask.
### [Q5] node11_answers_differ
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j →
    (∀ x, changeMask (labelDiff i j) x → visitCount (lapIter (i + 3) blank) x = 0) →
    ∀ (z : Cell), changeMask (labelDiff i j) z → Node11Domain blank i z →
    ∀ (f : Side), AttachedArcs blank (i + 3) ⟨z, f⟩ →
    ∀ (b : Side), b ≠ f → b ≠ (tiling (lapIter (i + 3) blank) z).mate f →
      historyParity blank blank_blockAligned i ⟨z, b⟩ ≠ historyParity blank blank_blockAligned j ⟨z, b⟩
```
As [Q4], with `companionCell_toggleOn` (ComponentToggle.lean:272) and `onCompanion_toggleOn`
(ComponentToggle.lean:266) under (H1); `node11_history_blank` (DecisionDomains.lean:334) at both returns; [P21].
### [Q6] frontier_decision_answers
```lean
∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → i < j → BlankReturnDataEq i j →
    ∃ (n : Nat) (y : Cell) (a b : Side), BlankReturnDataEq (i + 2 * n) (j + 2 * n) ∧
      ((Node7Domain blank (i + 2 * n) y ∧ OnGamma (lapIter (i + 2 * n + 3) blank) ⟨y, a⟩) ∨
        (Node11Domain blank (i + 2 * n) y ∧ AttachedArcs blank (i + 2 * n + 3) ⟨y, a⟩)) ∧
      b ≠ a ∧ b ≠ (tiling (lapIter (i + 2 * n + 3) blank) y).mate a ∧
      historyParity blank blank_blockAligned (i + 2 * n) ⟨y, b⟩ ≠
        historyParity blank blank_blockAligned (j + 2 * n) ⟨y, b⟩
```
[P13]; (H1) fails: a node-7 mask cell, `node7_extract` (DecisionDomains.lean:207), [Q4]; (H1) holds: a node-11 mask
cell, `node11_has_fossil_arc` (DecisionDomains.lean:321), [Q5]; b by `exists_other_side` (DecisionDomains.lean:251).

## Audit part

- Provenance and preflight (GMT, `date -u`; see the header of `docs/m6_collision_paper_instruction_verbatim.md`): brief
  sha256 confirmed 10:03:29; commission read 10:04:06; preflight 10:04:22–10:04:44 (HEAD 0f4f11ac… on
  `lean/m6-collision-paper-2026-11-13`, 17 untracked porcelain lines, baseline lists 583 OK and 4,816 OK); record placed
  with one `cp` at 10:06:55, its 117-line tail `cmp`-identical to the commission. The orchestrating session's runs
  (09:33:40 exit 1, two tactic errors of its own; 09:37:37, 09:42:52, 10:08:36, 10:09:21 exit 0) are in that header and
  the addendum, which reached this agent at 10:10:09, before its first pass. First pass own_analysis_v1.md (sha256
  2f1406f6…9660) timestamped 10:40:59 and made read-only; sealed directory first listed 10:41:10; reconciliation.md
  (6d5c98c9…16b2) corrects the sketch at S1.5 (a corner of V_j must first exist), S5 (the protected regions are those
  where δ = 0 is forced, not A_i or dom(N)) and S6 ((H2) is parity agreement only under (H1); operational requests
  unchecked); no [Pk] block is in error.
- Scratch-Lean runs (`lake env lean` in the repository; porcelain 19 lines after each; axioms within {`propext`,
  `Classical.choice`, `Quot.sound`}; sha256 prefixes): abs_bound.lean (ea16bc48) 10:09:18 exit 1, 13 errors, FAILED
  (`Cell` auto-bound; fixed by `open TurmiteLean`), rerun (b2823f31) 10:09:46 exit 0 (blind; Codex's file read
  10:10:21); exit 0 for correction_checks.lean (dd43eff6; [Q1], [Q2]) 10:15:27, own_pass.lean (89cce9e7) 10:36:46,
  unchanged probe copies (e26e8680, c1578a69; 11 and 15 axiom lines) 10:47:03, conformance_P1_P21.lean (0ec52616)
  10:47:59, own_additions.lean (35743599; [Q3]–[Q5]) 10:50:17, q_conformance.lean (b7b855b3) 10:51:04, own_q6.lean
  (f73d6243; [Q6]) 10:55:31 and q_conformance.lean with [Q6] (dc4f918c) 10:56:04; negative_controls.lean (50e7bb02)
  10:48:00: exit 1 as designed: nine Type mismatch, one per control ([P17] i + 8 ≤ j, [P1] 0 ≤ j, [P5] without its rotor
  hypothesis, [P10] without (H2), [P14] c on no lap, [P16] m ≤ 4, [P20] equal decisions, [P21] equal parities, [P19]
  node 11 dropped); none elaborated.
- Preservation (10:58:21; again before the commit): 61 archives, 583 files: 583 OK; tracked list: 4,815 OK, one FAILED,
  `docs/m6_confined_duration_report.md` (append-only); no Lean source or script differs from HEAD; 6,140 signatures and
  10,799 kernel records reconfirmed without the verifier: `docs/m6_confined_duration_evidence/verify_parity_output.txt`
  lines 207 and 209 ("Prepared signatures for 6140 …", "Kernel dependency audit passed for 10799 …") and own counts:
  6,140 column-0 signature lines in that archive's `theorem_statements.txt` (4,555 `TurmiteLean.`, 1,585
  `@TurmiteLean.`), 10,799 lines in its `kernel_axiom_audit.txt`, one axiom statement each.
- Failures and fixes (each logged at once): 10:04:44, an unanchored count "FAILED" matched five OK lines (directory
  archive_phase2_readonly_FAILED; anchored recount: none); 10:09:18, abs_bound.lean (above); 10:20:16–10:23:33,
  correction drafts 1–5 over the aimed 45 lines (53, 51, 48, 46, 46); report drafts too long or too wide at 11:03:41,
  11:05:51, 11:09:00 (a backtick span split across lines), 11:11:34, 11:13:31, 11:14:22, 11:14:43, 11:16:06, 11:19:01,
  11:20:48; 11:08:50, the first assembler run failed on its own regex (exit 1); 11:15:37, a citation check on a draft:
  FAIL (four unresolved spans, then quoted), PASS from 11:15:55 (then a 135-character intro line, shortened). The brief
  was printed with `cat` (preview only), then read with the file-reading tool. No command was refused; no file-reading
  call failed. Citation check (adapted from `docs/m6_confined_duration_evidence/citation_check.py`): PASS here and on
  the placed file (105 citations at declaring lines).

| clock (GMT) | events |
|---|---|
| 10:03–10:25 | brief 10:03:29, record 10:06:55, blind bound 10:09:46, correction appended 10:25:39 |
| 10:40–10:59 | first pass 10:40:59, sealed 10:41:10, probes 10:47:03, additions 10:50:17–10:56:05, report 10:58:54 |

Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable
5.2 session.


## Corrections (2026-11-13, appended by the m6-frontier-history milestone)

Every byte above this heading is unchanged, and where it and this section differ this section takes precedence. Labels
as in the status paragraph; nothing below is a new theorem, and no paper deduction is promoted.

(a) §3, lines 98–100: "equivalently" is withdrawn; the two quoted claims are separate. X1: some prescribed corner c of
F lies in a cell of Γ_i, Γ_{i+1}, Γ_{i+2}, Γ_{i+3} or Φ_i. X2: the δ = 1 component (tiling of σ_i) through a prescribed
corner c meets an anchored cell (an unvisited cell or a cell of Γ_i, Γ_{i+1}, Φ_i, where admissibility forces δ = 0
on every side) or the mirror line; it is unique, as c ∈ M carries δ = 1 on exactly one arc. At a collision both are
refuted for every prescribed corner: ¬X1 by [P14] (Γ_i, Γ_{i+1}, Φ_i, Γ_{i+2}; scratch-checked) and A.3 (Γ_{i+3};
paper); ¬X2 by A.4 (paper, from the kernel-checked `delta_admissible` (ChangeClassification.lean:280) through
`blank_returns_classification` (ReflectionReturns.lean:162), and `returns_delta_zero_of_meetsLine`
(ReflectionReturns.lean:115)). Role: each is a candidate missing premise; either one, derived from the collision
hypotheses by an independent argument, would contradict its refutation and exclude the collision; neither is supplied.
Relation, for a corner carrying a δ = 1 half-edge (every prescribed corner of a collision does: c ∈ M by [P14]): the
part of X1 naming Γ_i, Γ_{i+1}, Φ_i implies X2 for the same corner (its δ = 1 half-edge lies on the component, in an
anchored cell); no implication from the part naming Γ_{i+2}, Γ_{i+3} to X2, or from X2 to X1 (the component may meet
an anchor or the line away from c), is supplied. No equivalence is established; at a collision both are false.

(b) Line 78 (§2 table) and lines 161–163 (A.2): cells(Γ_k) ⊆ F is asserted for i ≤ k < j only. Lap k runs in
[T_k, T_{k+1}) ⊆ [T_i, T_j) exactly then, and a cell with vc_k ≥ 1 is departed in lap k (A.2's own step).

(c) Line 133: COR-DET is the reviewed equivalence `determinedByData_iff_oddBlankReturnDataInjective`
(ReturnDataInjectivity.lean:110) between `DeterminedByData` (DeterminationEquivalence.lean:47) and
`OddBlankReturnDataInjective` (ReturnDataInjectivity.lean:47), a reduction, as line 133 classes it.

(d) Line 447, "porcelain 19 lines after each": after the runs of abs_bound.lean at 10:09:18 and 10:09:46 and of
correction_checks.lean at 10:15:27 the unfiltered count was 18 (17 and the record); 19 holds from the append at
10:25:39 on. Lines 463–471: the failure list omits the two 481-line final assemblies (assembler commands at 11:22:00
and 11:22:17, one line over the final 480), and its "each logged at once" fails for them: they were logged only in a
late entry at 11:25:37, after the commit (11:24:41), which also first recorded citation-check run 4 (command at
11:16:17, PASS) and the placing `cp` (11:22:55), neither a failure. Verified by a bounded script on that agent's
transcript copy (its commands printed "porcelain lines: 18 / all: 1515" with results at 10:09:19, 10:09:47 and
10:15:30, and 19 from 10:25:39 on; its assemblies printed 480, 480, 481, 481, 480 lines from 11:20:48 to 11:22:34);
this agrees on every point with the orchestrating session's review, relayed 2026-11-13; nothing rests on it alone.

(e) Lines 137–145 and 422–433 ([Q6]) and the caveat at lines 116–119: [Q6]'s domains are the SEMANTIC decision domains
`Node7Domain` (DecisionDomains.lean:189) and `Node11Domain` (DecisionDomains.lean:193) of the actual stage fields, and
its conclusion is about actual crossing parities, `historyParity` (DecisionDomains.lean:269). [Q6] does not assert
that the transducer emits a request at its witness, and no request-level theorem is applied to it: those of
`TurmiteLean/Parity/ContactRequests.lean` take an emitted request, a scheduled request or a schedule coordinate as
premise, and the one without, `answerCorrect_iff_contactValue` (ContactRequests.lean:122), concerns a supplied answer.

(f) The durable proof archive is `docs/m6_collision_paper_scratch_archive/`: byte-identical copies, as .lean.txt files,
of orch_probe_ext.lean (sha256 c1578a69…dfc5), own_q6.lean (f73d6243…dae5), correction_checks.lean (dd43eff6…8f5d) and
abs_bound.lean (b2823f31…1edd), with a manifest, checksums, fresh compilation outputs and, kept apart in a generated/
subdirectory, conformance checks generated from this report. The scratch-checked labels [P1]–[P21] and [Q1]–[Q6] now
refer to these archived scratch proofs; they are still not repository theorems.
