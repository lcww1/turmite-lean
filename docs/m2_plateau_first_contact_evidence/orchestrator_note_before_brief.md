# Orchestrating session's own note before the brief — plateau first contact (paper)

Written by the orchestrating session (Claude Fable 5.2) on 2026-11-27 before the brief for the subagent was written,
after reading these current sources at the baseline `52d93f11`: `TurmiteLean/Parity/Symbols.lean`, `Lap.lean`,
`ComponentToggle.lean` (lines 1–345), `AdmissibleChange.lean` (lines 1–200), `Companions.lean` (lines 20–131),
`ReturnSeparation.lean`, `ReturnChronology.lean` (lines 1–90), `ReflectionReturns.lean` (lines 1–215),
`Certificate.lean` (lines 1–80), parts of `Realisation.lean` (H1), `DecisionDomains.lean` (historyParity),
`ContactParity.lean` (lines 100–165), `Stage13ReturnWindow.lean` (lines 40–80), `IntervalVisits.lean` (head and
declaration list), `Highways/PlateauSeparation/Shadow.lean` (all), `EndStrip.lean` (lines 40–140),
`Highways/Plateau/Geometry.lean` (lines 236–275, 370–400). Everything below is a paper statement of mine unless a
declaration is named. Nothing was compiled, run or evaluated. It is kept from the subagent until its own pass is frozen.

Notation: σ_r = lapIter r Parity.blank, V_r, a_m, b_m, D_m as in the commission; odd i < j with BlankReturnDataEq i j;
δ = labelDifference i j; M = returnMask i j; c_r(x) = visitCount σ_r x.

## 1. Local laws (generic σ, M; symbols a in Fin 4, count c in {0, 1, 2})
flip0 a = a + 1 (a even), a + 3 (a odd). Table: flip0(a) + c versus flip0(a + c):
c = 0 equal; c = 2 equal (a even: both a + 3; a odd: both a + 1); c = 1 NEVER equal: flip0(a) + 1 = flip0(a + 1) + 2
(a even: a + 2 against a; a odd: a against a + 2). With `visitCount_toggleOn` (unconditional):

  (L) lapSymbols (toggleOn σ M) x = toggleOn (lapSymbols σ) M x + (2 if M x and visitCount σ x = 1, else 0).

Hence candidate A holds exactly as proposed (no further hypothesis), and candidate B holds exactly as proposed
(adding 2 switches the rotor, `rotorOf_add_two`; flip0 keeps it). The parity difference stays on all of M after any lap.
A double pass of a mask cell preserves the fixed-mask relation; the tile at the cell is switched in both fields alike.

## 2. Not asked but true: in an actual collision a mask cell is never doubly passed while the shadow holds
`stageCertificate blank blank_blockAligned r` is a `Certificate` for (σ_r, V_r) at EVERY r; `Certificate.h1` gives
H1 σ_r: a doubly passed cell has even symbol. If σ_{j+k} = toggleOn σ_{i+k} M and M x and c_{i+k}(x) = 2, then
c_{j+k}(x) = 2, so both symbols are even, against `parity_toggleOn`. So, whenever the field relation holds at offset
k, every mask cell has count 0 or 1 there. Consequence: the first single pass IS the first geometric contact, and
below τ the mask is off the origin curves (counts 0), so the stopped induction can also run on the existing
`lapSymbols_toggleOn` / `field_shadow_step` (hypothesis: counts vanish on M) — a simpler Lean route. The generic
double-pass case of law (L) is vacuous on the actual pair. (The commission says not to ASSUME the absence of double
passes; this derives it.)

## 3. M ≠ ∅, existence of τ, bounds
M ≠ ∅: `returns_even_cell_raised` (i < j, equal rotors) gives x with σ_j x = σ_i x + 1 and σ_i x even; σ_j = toggleOn
σ_i M forces M x. (Or `blank_stage_field_injective`.)
Existence: interval update σ_j x = σ_i x + increment(N(x)), N(x) = Σ_{r=i}^{j−1} c_r(x) (induction on `lapIter_succ'`
and the definition of `lapSymbols`). For M x: flip0(a) − a is 1 or 3, so N(x) is odd; a sum of terms in {0,1,2} is odd
only if an odd number of terms are 1. So EVERY mask cell is singly passed at some stage r with i ≤ r ≤ j − 1 (an odd
number of such stages). Double passes are accounted for: they contribute even amounts. τ := least k with a mask cell
singly passed at i + k; then τ ≤ j − i − 1, i.e. i + τ < j. And 3 ≤ τ from `returnMask_visitCount_zero`, `_one_zero`,
`_two_zero`.
Stopped shadow (induction on k with law (L)/A at the offsets below τ): σ_{j+k} = toggleOn σ_{i+k} M for k ≤ τ; equal
visit-count functions for k ≤ τ; V_{j+k} = V_{i+k} for k ≤ τ + 1; rotor fields at offset τ + 1 differ exactly on
S := {x : M x ∧ c_{i+τ}(x) = 1} ≠ ∅ (law B at σ_{i+τ}); also σ_{j+τ+1} ≠ toggleOn σ_{i+τ+1} M. All proposed
conclusions of the commission's section 5 hold as stated.

## 4. Plateau boundary
q = b_m + 1 − j ≥ 1. If q ≤ τ + 1: V_{j+q} = V_{i+q}; a_m ≤ i + q ≤ b_m (as i ≥ a_m, j − i ≥ 1), so V_{i+q} presents
D_m, so V_{j+q} presents D_m, so by the converse direction of `plateau_correspondence` j + q ≤ b_m; but j + q = b_m + 1.
Hence j + τ + 1 ≤ b_m. With parity (j odd, b_m even): j + τ + 2 ≤ b_m when τ is odd. Together:
3 ≤ τ ≤ min(j − i, b_m − j) − 1. New information beyond j + 5 ≤ b_m exactly when τ ≥ 5. Not a bound on τ from
permitted data, not uniform, not a contradiction.

## 5. Labels (structure behind the fixed mask)
`stageCertificate_succ_τ` + `stageCertificate_eq_history`: historyParity (r+1) = lapLabels σ_r (historyParity r), i.e.
adds gammaParity σ_r. While tilings agree (offsets ≤ τ, `onGamma_toggleOn`) the two added terms cancel, so the ACTUAL
label difference labelDifference (i+k) (j+k) equals δ for every k ≤ τ + 1, and returnMask (i+k) (j+k) = M there. For
k ≤ τ it is the difference of two certificates with one tiling, so δ is constant on the components of tiling σ_{i+k}
and zero on Γ_{i+k} (both origin labels equal). So the support U of δ is a union of components of every tiling
T_i, …, T_{i+τ}; for k < τ no cell of Γ_{i+k} carries a half-edge of U. This is NOT admissibility at later stages:
`companion_zero` can fail; it does fail at stage i + τ − 2 (the contact cell is a companion cell of lap i + τ − 1 by
`gammaCell_lap_confined`, as it is on Γ_{i+τ} and off Γ_{i+τ−1}). So for even τ the pair (i+τ−2, j+τ−2) cannot have
equal data (classification's necessary condition), and in general equal data at (i+k, j+k), k even, needs k ≤ τ − 3.
At the contact (offset τ): for a component K of U met by Γ_{i+τ}, every contact cell x has
parity σ_{i+τ} x = o + λ_K (cell equation; o the origin label, λ_K the label of K), the same for all contact cells of
K, and the opposite value in the upper history. So K is attached (all its contact cells exchanged) in exactly one of
the two histories; this is what the rotor discrepancy at τ + 1 is.

## 6. Reflection
Mirror line y = −1/2 runs along cell edges (`reflectCell c = (c.1, −1 − c.2)`, `OnMirrorLine`: midpoint ordinate −1 in
doubled coordinates). δ is reflection-invariant and zero on components meeting the line
(`blank_returns_classification`, conjuncts 3 and 4); stage fields and visit counts are reflection-invariant
(`lapIter_reflect`, `visitCount_reflect`). So M, S and the whole first-break event are mirror-symmetric; no cell lies
on the line. I see no restriction from reflection beyond symmetry of the event.

## 7. My expectation for the verdict
B: an exact normal form (stopped shadow, first contact necessarily a single pass, the two-sided bound
τ + 1 ≤ min(j − i, b_m − j), one-sided attachment at the break) without excluding an established family. The first
contact is FORCED, not forbidden. First unsupported implication: any step from "the two continuations differ in rotor
on S at offset τ + 1" to a contradiction with equal data at (i, j) — a difference at shifted times contradicts
nothing at i and j; and nothing examined links the post-break upper continuation to the lower one except the plateau
clock, which is already used. The bound is conditional on τ, which is not computable from permitted data here.
Smallest next Lean statements, if wanted: the two generic local laws; no double pass on the mask under the field
relation (H1 twice); stopped field/visited shadow from a zero-count hypothesis below n (iterating
`field_shadow_step`, `visited_shadow_step`); existence of the first contact with 3 ≤ τ and i + τ < j; the margin
j + τ + 1 ≤ lastReturn m.
