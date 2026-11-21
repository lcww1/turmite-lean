# A paper-only reachability-obstruction audit of stage13Alternative (m6-stage13-reachability-audit)

**Status.** Verdict **C**: existing dynamical theorems supply a genuinely additional necessary
condition. A second odd return realising σ′ with the visited set of return 13 would have to be an
EARLIER return s ∈ {1, 5, 9} at which that visited set is already reached; every later return is
excluded. The earlier case stays open, reduced to one closed statement (§6). All deductions are paper
results, not kernel-checked; each link is a named kernel-checked declaration. No Lean was compiled, and
no command, script or argument of this report evaluates, steps, searches or enumerates anything; the
thought-level lapses of both parties, none of them used, are listed in the two appendices. Results use
concrete facts of stages 13 and 14 only, with theorems valid at every stage; arguments needing a named
theorem about an earlier stage appear only as routes not taken (§7). Levels: [A] kernel-checked
declaration; [B] paper deduction re-derived here; [B-read] a result of an earlier report, read only;
[C] proposed.

## §1 The exact reachability question

Notation: σ_k := `lapIter k blank`, V_k := `visitedIter k blank emptyVisited`, T_k the k-th return
time, λ_k := `historyParity blank blank_blockAligned k` (actual crossing parities at T_k), δ :=
`stage13Change` (Stage13ZeroForcing.lean:47), σ′ := `stage13Alternative` (Stage13ZeroForcing.lean:220)
= changedField σ₁₃ δ, M := the cells toggled by δ, K and ςK the components of `stage13Candidate` and of
its mirror in the tiling of σ₁₃. The question, not weakened to a certificate, a configuration or
another history, is

  (R)  ∃ s : Nat, s % 2 = 1 ∧ σ_s = σ′ ∧ V_s = V₁₃,

with the cases s < 13 and 13 < s kept apart. Not asked: determination on R, other alternatives,
other base returns.

## §2 The established baseline

[A], each without premise: δ satisfies `C13` (admissible, reflection-invariant, zero where the mirror
line is met), `Z13` (every maximal run), `HC13` (even half-columns) and `Cor13` (zero at corner cells
of V₁₃) and is nonzero — `stage13_zero_forcing_counterexample` (Stage13ZeroForcing.lean:205); σ′ ≠ σ₁₃
(`stage13Alternative_ne` (Stage13ZeroForcing.lean:223)); σ′ has the rotor field, tiling and complete
stored record of σ₁₃ (`stage13Alternative_rotor` (Stage13ZeroForcing.lean:239),
`stage13Alternative_tiling` (Stage13ZeroForcing.lean:248), `stage13Alternative_stageRecord`
(Stage13ZeroForcing.lean:258)) and a certificate with the visited set V₁₃ and the origin label of
return 13 (`stage13Alternative_certificate` (Stage13ZeroForcing.lean:276)). Also used:
`stage13Change_support_odd` (Stage13ZeroForcing.lean:101) — σ₁₃ is odd at every cell with a side where
δ is 1; `stage13Change_changeMask_iff` (Stage13ZeroForcing.lean:128) — these are exactly the toggled
cells; `stage13Change_half_column` (Stage13ZeroForcing.lean:165) — the half-column equation for every
column, the axis column included. Every condition the commission lists as known is thus satisfied and
is no obstruction; and "The certificate’s visited-set parameter is not evidence that an actual blank
history attains it together with σ′" (m6_stage13_reachability_audit_instruction_verbatim.md:113).

## §3 From a second return to a failure of OddBlankReturnDataInjective

[B] from [A]. `BlankReturnDataEq` (ReturnDataBridge.lean:57) i j is V_i = V_j ∧ (∀ x, rotorOf (σ_j x)
= rotorOf (σ_i x)) ∧ stageRecord σ_i V_i = stageRecord σ_j V_j, and `OddBlankReturnDataInjective`
(ReturnDataInjectivity.lean:47) is ∀ i j, i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j → i = j.
Assume (R) with s. (1) s ≠ 13, or else σ₁₃ = σ′ against `stage13Alternative_ne`. (2) BlankReturnDataEq
13 s: V₁₃ = V_s by (R); after rewriting σ_s = σ′ the rotor clause is `stage13Alternative_rotor`; after
rewriting σ_s = σ′ and V_s = V₁₃ the record clause is `stage13Alternative_stageRecord` reversed;
`blankReturnDataEq_symm` (ReturnDataBridge.lean:76) gives the pair (s, 13). (3) Both indices are odd, so
injectivity would give 13 = s: (R) implies ¬ OddBlankReturnDataInjective, and ¬ DeterminedByData by
`determinedByData_iff_oddBlankReturnDataInjective` (ReturnDataInjectivity.lean:110), with the ordered
pair (13, s) or (s, 13) of `not_determinedByData_iff_collision` (ReturnDataInjectivity.lean:116). (4)
This is equality of the permitted data: `commonPackage_of_blankReturnDataEq` (ReturnDataBridge.lean:115)
gives one stored record realising both returns and one oracle pair correct at both. (5) The label
difference is exact: `collision_change_data` (CollisionRunConstraints.lean:88), for odd r, s with
BlankReturnDataEq r s, makes λ_r + λ_s admissible for (σ_r, V_r) with σ_s = changedField σ_r (λ_r +
λ_s); at r = 13, `changedField_injective` (AdmissibleChange.lean:262) (a certificate, two admissible
changes, equal changed fields) gives λ₁₃ + λ_s = δ, so the actual labels differ exactly on K ∪ ςK.

Converse caution: excluding σ′ would not prove determination on R. A nonzero collision is any odd
i ≠ j with σ_j = changedField σ_i δ′ and V_j = V_i for an admissible δ′ ≠ 0 [B-read]
(m6_actual_return_collisions_report.md:125-126); (R) is only the instance i = 13, δ′ = δ.

## §4 The audit by area

G2 [B]: the cells where σ_s and σ₁₃ differ are exactly M: off M `changedField_of_not`
(AdmissibleChange.lean:115) keeps the symbol, on M `changedField_of` (AdmissibleChange.lean:111)
applies flip0, which moves it by one (`flip0_val_sub` (ChangeSymbols.lean:40)); σ₁₃ is odd on M, so σ′
is even there and one lower.

**(a) Integer counts and chronology.** The decisive fact is chronological: [A]
`extremal_single_visit` (NonRepetition.lean:252) — for any start and times a < b with the same head
cell and heading and equal rotor fields, some cell is departed exactly once in [a, b), even at a, and
one higher at b.

X [B]: no s > 13. Take a = T₁₃ < b = T_s (`returnTime_lt_of_lt` (BoundedReturns.lean:72)); both
states are at the origin heading north (`atOrigin_W_returnTime` (Returns.lean:225)); their fields are
σ₁₃ and σ′ (`W_returnTime_symbols` (Returns.lean:199)), with equal rotor fields. The theorem gives c
with σ′ c = σ₁₃ c + 1 and σ₁₃ c even; c changes, so c ∈ M (G2) and σ₁₃ c is odd
(`stage13Change_changeMask_iff`, `stage13Change_support_odd`) — a contradiction. Neither the visited-set
clause nor oddness is used: no stage after 13 equals σ′. Each changed cell is odd at 13 and must go
DOWN by one, whereas the extremal cell between two returns with equal rotor fields goes UP by one from
even. The certificate, the run families and the record see only parities, for which −1 and +1 agree:
this information is absent from C13, Z13, HC13 and Cor13. For s < 13 the theorem is satisfied (σ′ is
even on M and gains one by 13).

In counts: `W_symbols_interval` (IntervalVisits.lean:103) makes the departures from a cell in the
interval congruent modulo 4 to its symbol change — for 13 < s, ≡ 0 off M and ≡ 3 on M, never the one
departure of the extremal cell; congruences are not promoted to equalities. The session’s pass-count
criterion — `blank_symbol_eq_increment_visitTotal` (VisitFluxSymbols.lean:24) and
`blankVisitTotal_succ` (VisitFlux.lean:117) make σ_j c = σ_i c iff the lap pass counts of c over [i, j)
sum to 0 modulo 4 — excludes s = 15 at a cell passed once by lap 13, which is unchanged by
`changeMask_visitCount_zero` (AdmissibleChange.lean:173) and passed at most twice by lap 14
(`visitCount_le_two` (Lap.lean:73)); the axis edge’s cell is such a cell (a flagged stage-13
consequence). X subsumes it.

Q [B]: s ≡ 1 modulo 4. Take L with V₁₃(0, L) = false (`column_unvisited_cutoff_exists`
(VisitFluxRuns.lean:102)), so V_s(0, L) = false. `axis_column_symbol_flux_emod_four`
(VisitFluxAxis.lean:52), hypothesis (0, L) unvisited, makes the alternating column-0 symbol sums at 13
and at s ≡ 13 and ≡ s. Their difference is the alternating sum of the change contributions of δ
(`column_changedField_sum_sub` (ChangeSymbols.lean:85)), which `column_change_sum_emod_four`
(ChangeParityCount.lean:215) makes ≡ twice the half-column parity at u = 0; its hypotheses are cross
and arc constancy (`stage13Change_admissible` (Stage13ZeroForcing.lean:71)) and δ = 0 at the axis
half-edge (`stage13Change_zero_of_meetsLine` (Stage13ZeroForcing.lean:84)) and at the unvisited (0,
L). That parity is 0 (`stage13Change_half_column`); so s ≡ 13 ≡ 1. This makes the planar report’s N3
[B-read] (m6_planar_enclosure_report.md:137) unconditional for δ.

Already satisfied: the modulo-4 run balances at both returns are, for an admissible change, the run
equations (m6_collision_constraints_report.md:292-293), that is Z13; the even half-columns are HC13.
New but unresolved: each half-edge lies on a number of interval laps of the parity of δ there (exact
counters at returns, `W_returnTime_counters` (Returns.lean:207)); the exact integer balance
`column_interval_visit_balance` (VisitFluxRuns.lean:129) at both returns; the planar N2. They
constrain the laps between the returns; a lift of modular data to integer counters would still need one
legal trajectory realising it, which is (R) itself. Abstract visit totals agree with departures only
modulo 4 (m6_finite_flux_report.md:264), so neither stands in for the other here.

**(b) Equal visited sets and confinement.** E [B]: `visited_mono_le` (VisitedSet.lean:108) and
`W_returnTime_visited` (Returns.lean:203) turn V_s = V₁₃ into V_k = V₁₃ for every k between s and 13,
the head staying inside V₁₃ (`equal_visited_returns_confined` (EqualVisitedDuration.lean:54) [A]). For
s < 13 one lap more: by `visitedIter_succ'` (Returns.lean:117), V_{s+1} = lapVisited σ′ V₁₃, and
`lapVisited` (Lap.lean:88) reads σ only through visit counts, equal for σ′ and σ₁₃
(`visitCount_eq_of_tiling` (ChangeClassification.lean:82) with `stage13Alternative_tiling`); so
V_{s+1} = V₁₄ and V₁₃ = V₁₄. For 13 < s the same argument would force V_k = V₁₃ for 13 ≤ k ≤ s + 1,
moot by X. `equal_visited_returns_duration_bound` (EqualVisitedDuration.lean:77) bounds the elapsed
time; with positive lap lengths (`returnTime_lt` (Returns.lean:96)) it bounds the index too, and s ≤
T_s < 2·m·4^m for any duplicate-free presentation of V₁₃ of length m [B]
(`confined_interval_duration_lt` (ConfinedDuration.lean:124) on [0, T_s], confined by
`blank_head_visited_upto_return` (EqualVisitedDuration.lean:34), then `returnTime_ge`
(Returns.lean:103); as in (m6_confined_duration_report.md:399-400)). A finite bound permits a complete
search in principle; none is authorised or run. Eventual growth of the visited set does not forbid
confinement over these laps. `corner_avoidance` (CornerAvoidance.lean:87) [A] keeps corners of V₁₃
untouched: its static shadow is Cor13, satisfied; its dynamical content is unresolved.

**(c) Non-repetition and label separation.** `core_state_no_repeat` (NonRepetition.lean:235) and
`blank_stage_field_injective` (ReturnSeparation.lean:61) require different fields at different returns:
σ′ ≠ σ₁₃ satisfies them, and they make s unique. `returns_label_separation`
(ReturnSeparation.lean:66) asks for a differing label: §3 (5) gives them on K ∪ ςK. Satisfied, not
contradicted. Field injectivity is not injectivity of the permitted data: here the fields differ while
the data agree. The extremal refinement of non-repetition is X.

W [B]: s ≤ 9. For s < 13, `collision_change_data` at (s, 13) makes δ″ := λ_s + λ₁₃ admissible for
(σ_s, V_s) with σ₁₃ = changedField σ_s δ″, its mask M (G2). The fields `gamma_zero`, `next_gamma_zero`
and `companion_zero` of `AdmissibleChange` (AdmissibleChange.lean:63) with `gammaCells_succ_subset`
(DecisionDomains.lean:90) keep M off the origin curves of laps s, s + 1, s + 2. Were a cell of M
untouched by laps s to 12, `iter_symbol` (Transport.lean:132) would give σ₁₃ = σ_s there, against G2;
so a lap k with s + 3 ≤ k ≤ 12 passes it, and s ≤ 9 — K9 and K10 [B-read]
(m6_actual_return_collisions_report.md:156-157), re-derived for this pair.

**(d) Last contact, formation and frontier history.** First occurrence:
`blankResidualOccurrence_lower_bound_thirteen` (Stage11ResidualTarget.lean:156) [A]. Under (R) with
s < 13, `BlankResidualOccurrence` (Stage3ResidualTarget.lean:41) at s is the residual predicate of
(σ′, V₁₃). NoOcc [B]: nothing satisfies it. A witness’s own cell would be odd in σ′ and off the origin
curve (`allOddCornerFreeResidual_own_cell` (Stage5ResidualTarget.lean:68)), so off M and in the odd
off-curve set of stage 13 (`stage13_odd_off_iff` (Stage13ResidualTarget.lean:83)); each case of
`stage13_candidate_cases` (Stage13ResidualTarget.lean:253) breaks a clause at σ′: the loop (even in σ′),
a row below the line, or a nearby half-edge (`stage13Nearby_connected` (Stage13ResidualTarget.lean:224))
at an even cell (off M, still even), an origin-curve cell (tiling-only) or a corner. So the minimality
is satisfied, and the transfer that the commission requires does not hold: (σ′, V₁₃) carries no
occurrence. Last-contact and formation data are
facts of the authentic history before 13; comparing the bit at 13 with the bit at s is the frontier
report’s (U), equivalent to `OddBlankReturnDataInjective` [B-read] (m6_frontier_history_report.md:99-100):
circular.

**(e) Conditions left unanalysed earlier** — N2, N3 and those of the collision-paper and
frontier-history reports (m6_residual_run_dynamics_report.md:258-260). N3 gives Q; N2 stays
unresolved; the collision paper’s corner profile (even at the earlier return, one higher at the later)
is, at the top-right corner, `extremal_single_visit`, and gives X; its scratch-checked [P16] and [P17]
[B-read] would sharpen W to s ≤ 7; the frontier refinements agree with W.

**(f) Reconstruction and reversibility.** The blank replay [B-read] (m6_blank_replay_report.md:140)
covers every odd return with a given visited set; with field injectivity its candidates for V₁₃ would
decide (R) — a finite search, bounded and connected to the blank start by construction, not authorised.
Backward reconstruction from σ′ needs walker reversibility, not formalised [B-read]
(m6_frontier_history_report.md:83), and its reaching the blank start would be (R) itself. A record-based
reconstruction cannot separate σ′ from σ₁₃, which share the record (m6_prefix_reconstruction_report.md:66).

## §5 The obstruction table

| precise condition | source and hypotheses | consequence under (R) | status for σ′ | additional information or missing lemma |
|---|---|---|---|---|
| certificate, C13, Z13, HC13, Cor13, rotor, tiling, record | Stage13ZeroForcing [A]; none | — | already satisfied | — |
| distinct fields; label separation | `core_state_no_repeat`, `returns_label_separation`; i < j, equal rotor fields | fields differ; labels differ on K ∪ ςK | already satisfied | s is unique |
| extremal single visit | `extremal_single_visit`; a < b, equal pose and rotor fields | no s > 13 | exclusion proved on paper | the sign of the change |
| mask off three laps | `collision_change_data`, `gammaCells_succ_subset`, `iter_symbol`; odd indices | s ≤ 9 | new necessary condition, application unresolved | [P17]: s ≤ 7 |
| axis flux at both returns | `axis_column_symbol_flux_emod_four`; (0, L) unvisited | s ≡ 1 mod 4 | new necessary condition, application unresolved | s ∈ {1, 5, 9} |
| run balances mod 4; even half-columns | collision constraints; δ admissible | Z13, HC13 | already satisfied | integer form: lift problem |
| equal visited sets | `equal_visited_returns_confined`, `visited_mono_le`; V_s = V₁₃ | V₉ = V₁₃ | new necessary condition, application unresolved | (O1), §6–§7 |
| interval crossings, departures, N2 | `W_returnTime_counters`, `W_symbols_interval`; none | parities equal δ | new necessary condition, application unresolved | the laps between |
| first occurrence at 13 | `blankResidualOccurrence_lower_bound_thirteen`; none | an occurrence for (σ′, V₁₃) | already satisfied | NoOcc |
| last contact, formation | frontier report (U) | equal combined bits | circular/reformulation | equivalent to injectivity |
| replay, backward reconstruction | replay coverage; reversibility unformalised | decides (R) | outside the permitted method | search not authorised |

## §6 The strongest supported deduction and the verdict

Paper result, not kernel-checked, from X, W, Q and E, with the hypotheses stated where used:

  (R) ⟹ s < 13 ∧ s ≤ 9 ∧ s % 4 = 1 ∧ V₉ = V₁₃, so s ∈ {1, 5, 9}.

Verdict **C**: a genuinely additional necessary condition — C13, Z13, HC13 and Cor13 see neither the
direction of a symbol change nor any stage but 13 — equivalent neither to (R) nor to injectivity nor to
(U). Proposed lemma [C] for a future Lean commission, every hypothesis an existing declaration:

  ∀ s, s % 2 = 1 → lapIter s blank = stage13Alternative → visitedIter s blank emptyVisited =
    visitedIter 13 blank emptyVisited → s < 13 ∧ s ≤ 9 ∧ s % 4 = 1 ∧
    visitedIter 9 blank emptyVisited = visitedIter 13 blank emptyVisited

Remaining obligation, unproved: (O1) visitedIter 9 blank emptyVisited ≠ visitedIter 13 blank
emptyVisited. With the lemma, (O1) gives ¬ (R).

## §7 The remaining gap

The later case is closed on paper; the earlier case reduces to (O1). The smallest unresolved
distinction between σ′ and an actual return: whether the blank history kept its visited set fixed from
return 9 to return 13 while turning σ′ into σ₁₃.

Route not taken, awaiting the author’s ruling: the printed statements `visitedIter_eight_blank`
(BlankStage89.lean:148), `visitedIter_nine_blank` (BlankStage89.lean:164), `visitedIter_ten_blank`
(BlankStage1011.lean:160), `visitedIter_eleven_blank` (BlankStage1011.lean:178),
`visitedIter_twelve_blank` (BlankStage1213.lean:150) and `visitedIter_thirteen_blank`
(BlankStage1213.lean:170) have right-hand sides giving V₈ = V₉ = V₁₀ and V₁₁ = V₁₂ = V₁₃ by logic;
then (O1) is the sealed note’s closed statement (G10) — some cell of the lap-10 trace lies outside
blankCore and blankRing. These are facts about stages 8 to 12, so nothing is asserted from them, and
(G10) has not been evaluated. Also not asserted, flagged: V₁₄ = V₁₃ (a consequence of stage-13
statements, stated by no named theorem), the note’s V₁₅ = V₁₃ (through a stage-8 statement), and its
exclusion of s = 11 through stage-12 visit counts (W and Q exclude s = 11 anyway). If (O1) failed,
s ∈ {1, 5, 9} would remain, each a comparison with σ′ that this commission forbids.

## §8 One recommended next step

A Lean milestone, recommended and not commissioned here. Exact statement sought: ¬ (R), from the lemma
of §6 and (O1), with its general core — for returns i < j of the blank start with equal rotor fields
and σ_j = changedField σ_i ε, some cell of changeMask ε is even at i, so an alternative supported on
cells all odd at its base return can only be an earlier return. It resolves (R) if (O1) holds. Still
open: determination on R and `OddBlankReturnDataInjective` (other admissible changes at 13, other base
returns), and whether any collision exists. The lemma and the general core need no new evaluation;
(O1) needs no new trajectory evaluation, but the author’s ruling on reading concrete facts of earlier
stages.

## Appendix P — citations and premises

Declarations [A], at their declaration lines: `stage13Change` (Stage13ZeroForcing.lean:47),
`stage13Alternative` (Stage13ZeroForcing.lean:220), `stage13Alternative_ne` (Stage13ZeroForcing.lean:223),
`stage13Alternative_rotor` (Stage13ZeroForcing.lean:239), `stage13Alternative_stageRecord`
(Stage13ZeroForcing.lean:258), `stage13Change_support_odd` (Stage13ZeroForcing.lean:101),
`stage13Change_changeMask_iff` (Stage13ZeroForcing.lean:128), `stage13Change_half_column`
(Stage13ZeroForcing.lean:165), `BlankReturnDataEq` (ReturnDataBridge.lean:57),
`OddBlankReturnDataInjective` (ReturnDataInjectivity.lean:47), `collision_change_data`
(CollisionRunConstraints.lean:88), `changedField_injective` (AdmissibleChange.lean:262),
`extremal_single_visit` (NonRepetition.lean:252), `atOrigin_W_returnTime` (Returns.lean:225),
`W_returnTime_symbols` (Returns.lean:199), `axis_column_symbol_flux_emod_four` (VisitFluxAxis.lean:52),
`column_change_sum_emod_four` (ChangeParityCount.lean:215), `gammaCells_succ_subset`
(DecisionDomains.lean:90), `iter_symbol` (Transport.lean:132), `visited_mono_le` (VisitedSet.lean:108),
`visitCount_eq_of_tiling` (ChangeClassification.lean:82), `stage13_candidate_cases`
(Stage13ResidualTarget.lean:253). Report passages: (m6_actual_return_collisions_report.md:125-126),
(m6_actual_return_collisions_report.md:156-157), (m6_planar_enclosure_report.md:137),
(m6_collision_constraints_report.md:292-293), (m6_confined_duration_report.md:399-400),
(m6_frontier_history_report.md:99-100), (m6_residual_run_dynamics_report.md:258-260); the commission
(m6_stage13_reachability_audit_instruction_verbatim.md:113). Statement texts: the subagent’s ledger,
146 entries, all exact.

Re-derived for this report: §3; G2; X; W; Q; E with its one-lap extension; the index bound; NoOcc; the
"already satisfied" readings in (a)–(c); the check of the sealed note’s pass-count argument. Only read:
the K9/K10 and N1–N4 derivations, [P9], [P16], [P17], the frontier report’s (U) ⟺ injectivity, the
replay coverage (report only; the replay sources stayed closed) and the record-based reconstruction.

Material deviations. The subagent logged six thought-level entries, none used in any argument: 21:43
(placing the loop’s cells in a named set), 21:55 (reasoning past stage 14 toward lap 15), 21:55
(deriving V₁₄ = V₁₃, flagged), 22:00 (stage-12 visit counts for s = 9), 22:06 (a numerical evaluation
of N3 for δ, replaced by the symbolic Q) and 22:18 (a stage-13 symbol and a footprint comparison,
stopped), all GMT. In Phase A2 two read-only commands failed and were rerun (a hash check run from the
wrong directory; a loop that zsh did not split); some paths were written through shell variables
holding absolute paths.

## Appendix V — verification by the orchestrating session

**Method.** A Claude Opus 5.5 subagent made the audit in a blind first pass, frozen at 22:29:59 GMT on
2026-11-20 (its analysis file: sha256 114b4082…e8f1) before it saw the orchestrating session's own sealed
note (frozen 21:46:08; sha256 e2e89946…f176); it then reconciled the two against the sources and returned
the text above. Notes, ledgers and logs stay outside the repository: two documents only are authorised.

**Checked by the session.** By script, on this file: 69 declaration citations, 12 passage citations and
the 146 ledger texts, all exact. By reading the printed statements and the cited passages: §3, G2, X, W,
Q, E and NoOcc re-derived and found sound; each [B-read] passage says what is claimed for it; apart from
the specialisations W (of K9 and K10) and Q (of N3), the arguments behind those passages were re-derived
by no one. Before the commit: the 5,453 pre-existing tracked files (4,841 archive files among them) and
the author's 1,514 untracked files byte-identical to the baseline; no file under `TurmiteLean/`,
`scripts/` or `.lake` newer than the subagent's launch; no `.lean` file written in the repository or the
scratch area. The subagent's transcript up to its second hand-back: one tool call per message, no `lake`
or `lean`, nothing written into the repository. At its launch the harness displayed to it, unasked, the
session's project notes, the index of its notes and a git-status snapshot of the application project; its
log describes the index (the zero-forcing round's result and open questions, push facts, the session's
rules) and says it used none of it.

**The session's deviations.** Its sealed note was weaker and partly wrong: the subagent lists nine errors,
the gravest that the note called the later case open beyond s = 15, which X refutes. The note also
compared the printed visited-set statements of stages 8 to 13 and used stage-12 visit counts and a
stage-8 statement — the wider reading, relied on nowhere above (§7). Three thought-level steps, no value
written and none used: starting to think what symbol σ′ has at four cells; a guess that lap 14 leaves
V₁₃; a stage-15 symbol put as "stage-13 symbol plus one or two". Before this file was first placed, one
read-only command of the session failed (an unsupported `grep` option) and one estimated time in its
log was corrected. In Phase B the subagent stopped before staging, on inexact sentences of the session's
in this appendix and in the commit message; they were corrected before the commit.

**Changed in the returned text.** Two sentences, neither mathematical: the Status sentence on what was
not done (it read "Nothing was compiled, evaluated, stepped, searched or enumerated", against the logged
thought-level lapses; the lines after it are rewrapped) and the sentence on the transfer in §4 (d).

**For the author's ruling.** Whether named theorems about stages below 13 may be applied symbolically;
whether (O1) may be decided from the two reviewed statements; whether V₁₄ = V₁₃ and "lap 13 passes the
axis edge's cell once" are consequences or new stage facts.

Attribution: Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable 5.2 session.

## Corrections (2026-11-20, appended by the m6-stage13-reachability-exclusion milestone)

The report as committed (317 lines, 25,825 bytes) stands unchanged above; this section follows it after
one blank line. The two corrections are the author's review findings on this report
(`docs/m6_stage13_reachability_exclusion_instruction_verbatim.md`, section 2). The section was written
by the orchestrating session (Claude Fable 5.2): a first version was appended on 2026-11-20, before any
Lean of the new milestone was written, and it was revised on 2026-11-21, before the commit — in four
places that the subagent's review found inexact (the first and the last sentence of this paragraph as
they then stood, one clause of Correction A, the mirror-line clause of `C13`) and, on the session's own
re-reading, in the wording of the zero clauses of `C13`, in the scopes of `Z13`, `HC13` and `Cor13`,
and in the last sentence of Correction B, which now names both places of the phrase it quotes; the
reference to the theorem `stage13Alternative_not_later` in Correction B was added then. Verdict C
stands as given. No derivation of §3, §4 or §6 is changed: Correction A corrects one cell of the §5
table, and Correction B withdraws two descriptive statements — one of them the clause given as the
ground of the verdict — and puts a narrower one in their place.

**Correction A — the row "first occurrence at 13" of the obstruction table (§5, line 194).** The row
reads "| first occurrence at 13 | `blankResidualOccurrence_lower_bound_thirteen`; none | an occurrence
for (σ′, V₁₃) | already satisfied | NoOcc |". Its third column, the consequence under (R), is incorrect
as written: the report derives no occurrence for (σ′, V₁₃) from (R), and its argument NoOcc (§4 (d))
establishes that there is none. The intended reading is that of §4 (d): minimality could contradict (R)
with s < 13 only through a residual occurrence at s, which under (R) would be an occurrence for
(σ′, V₁₃); since none exists, minimality supplies no contradiction by this route. Read the row as:
consequence under (R) — none (a contradiction by minimality would need an occurrence for (σ′, V₁₃));
status — already satisfied (the bound 13 ≤ r is not violated); last column — NoOcc: no such occurrence,
hence no obstruction.

**Correction B — "see only parities" and "no stage but 13" (§4 (a), lines 88–89; §6, lines 204–205).**
Withdrawn: the sentence "The certificate, the run families and the record see only parities, for which
−1 and +1 agree: this information is absent from C13, Z13, HC13 and Cor13." and, in the verdict, the
clause "C13, Z13, HC13 and Cor13 see neither the direction of a symbol change nor any stage but 13".
Both say more than was shown. The definitions of these constraints involve neither parities alone nor
stage 13 alone: `C13` is admissibility for (σ₁₃, V₁₃) — consistency across edges, constancy along the
arcs of the tiling of σ₁₃, and zero on every half-edge of every unvisited cell of V₁₃ and of every cell
of `GammaCell σ₁₃`, of `GammaCell (lapSymbols σ₁₃)` and of `CompanionCell (lapSymbols σ₁₃)`, that is of
the current origin curve, of the next one and of the companions attached by the lap of
`lapSymbols σ₁₃` — together with reflection invariance and with zero on every half-edge whose component
of that tiling meets the mirror line; `Z13` is stated over the maximal column runs and the maximal row
runs of V₁₃, `HC13` over the unvisited cells (u, L), L ≥ 0, of V₁₃ in the even nonzero columns u, and
`Cor13` over the corner cells of V₁₃. They involve geometry, visitedness and a registered lookahead.
What is established is narrower: the concrete change δ satisfies C13, Z13, HC13 and Cor13 [A], and yet
for no s > 13 can σ₁₃ and σ′ be the fields at returns 13 and s, because `extremal_single_visit` then
requires a cell that is even at 13 and one higher at s, and every cell that δ changes is odd at 13
(X, [B]; kernel-checked, in the milestone that appends this section, as `stage13Alternative_not_later`,
Stage13ReturnWindow.lean). So these constraints do not enforce the chronological extremal-cell
requirement for two actual returns. No general independence of the constraints from chronology is
claimed; one counterexample supports none. In the status paragraph (lines 3–4) and in the verdict
(line 204), "a genuinely additional necessary condition" is to be read as exactly this: a requirement
on two actual returns that an alternative satisfying the four constraints can fail.
