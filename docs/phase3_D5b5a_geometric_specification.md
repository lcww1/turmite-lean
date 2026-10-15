# D5b.5a — Independent geometry of compressed Γ orbits

2026-10-15. **Specification only, for external mathematical review.** D5b.4c-b
R1–R4 is the accepted baseline. No new Lean declaration, import, verifier or
source change is made. D5b.5b is not authorised by this document.

## 1. Review outcome and status conventions

The proposed compressed support can be constructed directly from actual
one/two-step return traces, with no physical-curve pullback in its definition.
There is a paper proof of exact support reconstruction and, by exact-box
uniqueness, equality with the accepted full-orbit and physical cell boxes.
The existing termination hypothesis and explicit STAR suffice. A local
flanking containment needs no marked Γ or STAR on its full-orbit version.

Attachment does not imply strict growth relative to a companion's old box.
Strict box enlargement need not increase diameter; even an increased inclusive
diameter need not cross a scale threshold. Old Γ, old companion and intermediate
piece boxes are not automatically contained in a selected final curve box.
Their use as retained-material lower bounds requires explicit retention or
containment hypotheses. These conditions are not added to the reconstruction
or flanking theorems.

| Status used below | Meaning |
|---|---|
| **existing kernel theorem** | Exact accepted declaration, with unchanged source/type/dependency evidence |
| **new paper proof** | Proposed definition/argument in this document, not a new Lean certificate |
| **finite calculation** | Fresh, terminating finite trace/arithmetic check in ignored project output; not a kernel proof |
| **requires additional hypothesis** | A conditional result with the additional premise stated explicitly |
| **false** | Stronger assertion rejected by the stated counterexample |

All newly proposed theorem names are future names in `TurmiteLean.Phase3`.
Displayed interfaces are specifications, not compiled declarations. Existing
kernel evidence for connectivity does not certify the newly calculated boxes
or the proposed compressed geometric theorems.

## 2. Sources, accepted interfaces and an important carrier gap

Read-only references are `vant-hunts/MECHANISM.md`, corrected §§12gj–12gn,
especially §12gm P1/P3/P5 and §12gn; referee4's report §§2.4–2.5, 3.2–3.3 and
blind derivation P5; referee3's geometric-information corrections. The approved
D5a, D5b.4a and D5b.4c-a specifications and accepted D5b.4c-b report/sources
supply the current carriers. Reference scripts were inspected as text only.
No reference executable was imported or run.

| Dependency group | Actual accepted Lean interfaces | Precise use |
|---|---|---|
| A: physical returns | `Phase3.gammaReturnTime`, `gamma_return_time_bounds`, `gamma_return_forward_value`, `gamma_return_first_positive`, `final_non_gamma_neighbours`, `gammaReturnPermutation` | Actual one/two-step permutation and derived Γ neighbours |
| B: native compression | `gammaReturnClass`, `gamma_return_class_eq_iff`, `gamma_return_native_iff_final`, `gammaReturnOrbitBijection`, `gamma_return_to_final_class`, `gammaReturnAffectedBijection`, `gamma_return_affected_representative` | Inclusion on representatives, full/native/physical correspondence |
| C: fixed intervals and geometry | `Phase2.current_successor_final`, `current_left_inv`, `current_right_inv`, `current_interval_power_add`, `current_successor_start_port`; `interval_labels_cover`, `interval_box_exact`, `interval_support_finite`, `interval_support_outside`, `interval_empty_support`, `interval_empty_box` | Fixed full-F S-edge carrier, finite raw geometry, correct boundary cells |
| D: accepted final support/boxes | `Phase2.orbit_support_intervals`, `orbit_support_reconstruction`, `orbit_box_exact`, `orbit_box_curveBox`, `interval_reconstruction_class`; `BoundingBoxReconstruction.curveBox_exact` | Existing D3 geometric reconstruction; reused after carrier conversion |
| E: physical flanks | `Phase3.leftOldFlank`, `rightOldFlank`, `incoming_old_end`, `outgoing_old_start`, `oldStartVisit`, `final_flanking_predecessor`, `final_flanking_successor`, `star_non_gamma_flanks` | Three consecutive final labels and actual attachment-site coordinates |
| F: finite boxes/arcs | `BoundingBox.exact_family`, `exact_hull`, `exact_unique`, `hull_below`, `unionList_below`, `hull_idem`, `supportBox_exact`; `Configuration.arcCell_arc`, `arc_eq_iff`; `ExchangedArcGeometry.exchangedArc_cell` | Exact finite hulls and typed arc-to-cell projection |
| G: blocks/controls | `gamma_return_piece_commutes`, `gamma_return_piece_surjective`; `GammaPhysicalExamples.two_piece_companion_flanks`, `two_piece_flank_pieces_distinct`; `GammaReturnExamples.two_piece_return_table`; `GammaReturnOrbitExamples.c1_compressed_to_piece_not_injective` | Blocks are coarser than final curves; distinct pieces can share a final curve |

**Carrier gap, not an extra mathematical assumption.** The accepted D3
`OrbitSupport`/`orbitBox` take `Phase2.IntervalOrbitClass T F h`.
D5b.4c-b's full quotient is `CurrentIntervalOrbitClass T F h V`, where
`V = F.switchConfiguration T`. These are separately defined quotient types.
No accepted arbitrary-current support/box API or identity coercion is inferred.
S1 must prove the identity-on-intervals bridge described in §5. Its existence
follows from the existing `current_successor_final`; it is a new formal lemma.
Old/intermediate geometry is a further, separate interface (§8).

## 3. Exact frame and independent return-step contributions — GEO1

Fix exactly

```text
T : Configuration
F : ExchangedCells
h : SegmentExtraction.Terminates T F
γ : Phase3.MarkedOldOrbit T F h
star : Phase3.Star T F h γ
```

Let ℐ=`Phase2.Interval T F h`, G=`GammaInterval T F h γ`,
V=`F.switchConfiguration T`, f=`currentSuccessor T F h V`,
Ψ=`(gammaReturnPermutation T F h γ star).toFun`.
For J:ℐ write e(J)=`intervalEnd J`, s(J)=`intervalStart J`,
ε(J)=e(J).val.cell.val, σ(J)=s(J).val.cell.val,
A(J,c)=`IntervalSupport T F h J c`, β(J)=`intervalBox T F h J`.
Let OΨ=`GammaReturnOrbitClass ... star`, Of=`CurrentIntervalOrbitClass ... V`,
and Φ=`(gammaReturnOrbitBijection ... star).toFun`.
All sets of cells below are predicates `Cell → Prop`, with union meaning
logical disjunction/existential union. They are never cell counts or sums.

Physical forward traversal goes along the interval from its exit start to its
entry end, then crosses the actual new internal arc there. The product on entry
ports is S∘R; exit-start labels use R∘S. No segment/curve orientation is chosen.
The factorisation Ψ=δ∘Θ is accepted but is not needed to define any support.

### 3.1 Typed half-open return trace

For I:G put r(I)=`gammaReturnTime ... I` and define the dependent carrier

```text
GammaReturnStepIndex I := Fin (r(I))
returnStepInterval I k := currentIntervalPower T F h V k.val I.val
returnStepSite I k := ε(returnStepInterval I k)
returnStepArc I k := V.arc (F.global (e(returnStepInterval I k)).val)
```

The numerical trace and raw/local step supports use T,F,h,γ,I alone; STAR
is needed for the Γ terminal map and the native compressed quotient.

The complete routing record has labels J₀=I.val through J_r=(Ψ I).val,
J_(k+1)=f J_k, with one or two actual steps. All record fields are computed
from these existing maps; route/membership proofs are derived, not supplied
as new structure assumptions. The **contributions** use only departures
0≤k<r. They pair the incoming segment J_k with the new local arc at its end.
Geometrically this is the path from s(I.val) to s((Ψ I).val), whose local arc
at the last departure ends at that terminal start. It does not include the
terminal interval's raw segment a second time.

In particular:

- r=1: departure list `[I.val]`, with that raw segment and its local end cell;
- r=2: `[I.val, f I.val]`, with both raw segments and both local end cells;
- the arrival label Ψ I is Γ-owned; the second departure in r=2 is non-Γ;
- `current_successor_start_port` and cell preservation of the local pairing
  give σ(f J)=ε(J). Thus the last local cell already accounts for the terminal
  start coordinate. Its **end** coordinate belongs to the following return.

This half-open choice fixes endpoint bookkeeping without changing direction.
Including extra arrival decorations would need a separately proved orbit-union
identity; it is not the proposed primitive step definition.

### 3.2 Raw, local and physical arc supports

Define independently:

```text
ReturnSegmentSupport I c := ∃ k : GammaReturnStepIndex I, A(returnStepInterval I k,c)
ReturnExchangedSupport I c := ∃ k : GammaReturnStepIndex I, returnStepSite I k = c
ReturnStepSupport I c := ReturnSegmentSupport I c ∨ ReturnExchangedSupport I c
```

A(J,−) contains only cells outside F, by accepted `interval_support_outside`.
The local contribution lies in F. These two portions are disjoint as cell
sets, but different intervals, steps or orbits may overlap at cell coordinates.
Every occurrence retains its interval and actual arc identity before projection.

For precision, a compatible **combinatorial physical arc** carrier is V.Arc.
For J:ℐ and a:V.Arc define the raw predicate by

```text
∃ q : LatticeHalfEdge,
  ¬ F.Contains q.cell ∧
  survivingComponent T F q = (intervalGeometricSegment T F h J).val ∧
  V.arc q = a.
```

Call that predicate `RawReturnArc J a` and define

```text
ReturnArcSupport (I:G) (a:V.Arc) :=
  ∃ k:GammaReturnStepIndex I,
    RawReturnArc (returnStepInterval I k) a ∨ returnStepArc I k=a
```

At a departure add exactly `returnStepArc I k`, not both new arcs at that cell.
The cell projection of this arc union is exactly `ReturnStepSupport`, using
`SegmentGeometry.Support` and `arcCell_arc`; outside-F agreement ensures the
raw T segments are surviving V arcs. This conversion lemma does not assert
persistence/equality of old and new arc sets at F. A complete arc-set equality
with `V.CurveArcs` is an optional stronger interface, not needed for GEO1–2's
cell/box theorem; no continuous quarter-circle parameterisation is present.

### 3.3 Independent native-orbit support

For O:OΨ define

```text
GammaReturnSegmentSupport O c :=
  ∃ I : G, gammaReturnClass ... I = O ∧ ReturnSegmentSupport I c
GammaReturnExchangedSupport O c :=
  ∃ I : G, gammaReturnClass ... I = O ∧ ReturnExchangedSupport I c
GammaReturnSupport O c :=
  ∃ I : G, gammaReturnClass ... I = O ∧ ReturnStepSupport I c
```

The last predicate equals the union of the first two by elementary logic.
These definitions mention neither Φ, a full final class, a physical curve,
δ/Θ nor `PieceComponent`. Equality to O in the native quotient is independent
of the representative used to name O. If I∼ΨI′, quotient soundness gives the
representative-independence theorem for these supports directly, before any
geometric reconstruction theorem is used.

A finite enumeration can filter the existing `intervalLabels T F h` by old
owner γ and wrap its elements in G; no new finite carrier is needed. Filter
again by native class O and expand each r≤2 departure list. A finite union of
accepted finite raw supports and singleton site supports proves finiteness
**without using physical-curve finiteness or a pulled-back physical box**.
Repetitions/order are harmless. Every quotient class has a representative I;
k=0 is valid since r≥1, so ε(I.val) witnesses nonempty local support and hence
nonempty total support. If F is empty there is no γ input, not a default orbit.

Zero-arc segments have A empty and β=none; their local exchanged-cell
contributions remain. Fixed Ψ labels can have r=1 or r=2, so one cannot replace
the departure list with `[I.val]` merely because Ψ I=I. Repeated site cells and
different arcs at the same coordinate are combined by set union, not identified
as interval/arc/class identities.

## 4. Both inclusions and exact coverage — GEO1 paper proof

For H:Of define the raw full-native support

```text
FullNativeSupport H c := ∃ J : ℐ,
  currentIntervalOrbitClass T F h V J = H ∧ (A(J,c) ∨ ε(J)=c).
```

This proposed helper is independently specified on full interval labels; §5
identifies it with accepted D3 support. The main new target is

```text
∀ O : OΨ, ∀ c : Cell,
  GammaReturnSupport O c ↔ FullNativeSupport (Φ O) c.
```

**No foreign material (→).** Witness I and k<r. J=f^k I.val has the same full
native class as I.val by the native power laws. The accepted representative
formula gives `[I.val]_f = Φ([I]Ψ)=Φ O`. Either the raw support or the local
cell of J therefore witnesses full support. No global geometric theorem or
attachment-block membership is needed.

**Complete coverage (←).** It suffices to prove every full label J with
`[J]_f=Φ O` appears in a return departure of some Γ representative of O.
If J is Γ-owned, I=⟨J,ownership⟩ has Γ class O by injectivity of Φ and the
representative equation; J is its k=0 departure.
If J is non-Γ, let P=f⁻¹J. The accepted `final_non_gamma_neighbours` proves
P is Γ-owned. For I=⟨P,ownership⟩, f I.val=J is non-Γ, hence r(I)=2 and
k=1 is valid with departure J. Native equivalence of P,J and injectivity of
Φ prove `[I]Ψ=O`. This proves the reverse inclusion for both raw and local
support, including empty companion intervals.

The predecessor choice is the **actual inverse**, not a chosen orbit origin
or companion representative. The proof covers every non-Γ label independently
of its geometric length. No periodicity, extra termination or assumption of a
Γ-owned common meeting point is introduced.

Stronger false shortcuts: using only Γ raw segments loses the blank singleton's
companion material; omitting local cells fails the accepted all-empty square
control; substituting a piece-component fibre can merge two C1 final curves.

## 5. Connection to D3 and the actual physical curve — GEO1/GEO2

Propose `finalNativeIntervalBijection T F h : Bijection Of
(Phase2.IntervalOrbitClass T F h)`, written κ. Prove equality of full current
powers at V with D1 interval powers by induction using
`current_successor_final`. This gives both directions of the native relation
identity, two identity-on-label quotient lifts, both inverse laws and

```text
κ.toFun ([J]_f) = Phase2.intervalOrbitClass T F h J.
```

It follows by κ's injectivity and `orbit_support_intervals` that

```text
FullNativeSupport H c ↔ Phase2.OrbitSupport T F h (κ.toFun H) c.
```

The physical bijections also need a **coherence theorem**, not an assumption
that two bijections to the same type are equal. On a representative J,
`current_reconstruction_class` and `interval_reconstruction_class` identify
both physical outputs with the curve through `F.global (e J).val`. Subtype
extensionality and quotient induction give equality on every H. Composition
with the accepted Φ and its representative equation then proves

```text
GammaReturnSupport O c ↔
  V.CurveSupport ((gammaReturnAffectedBijection ... star).toFun O).val c.
```

Only this proof refers to the physical reconstruction. The support and its
finite enumeration were already defined independently.

## 6. Exact optional integer boxes — GEO2

Reuse `BoundingBox.OptionalBox`, `empty = none`, `point`, `hull`, `unionList`,
`Below` and `Exact` unchanged. For nonempty boxes, hull takes the minima of the
two lower coordinates and maxima of the upper coordinates. `Exact P b` means
b bounds P and is below every box that bounds P. It does **not** mean that
P fills every integer point of the rectangle.

Define the independent step decoration and native box by

```text
returnStepBox I := unionList (returnLabels I |>.map
  (fun J => hull (intervalBox T F h J) (point ε(J))))
BΨ(O) := supportBox (GammaReturnSupport O) (gamma_return_support_finite O).
```

An equivalent constructive implementation hulls `returnStepBox I` over a
complete finite Γ enumeration, using empty off native class O. Prove its
`Exact (GammaReturnSupport O)` by `exact_family`, `exact_hull` and the raw
`interval_box_exact`. `exact_unique` identifies it with BΨ, and proves order,
repetition, finite-enumeration and quotient-representative independence.
This establishes an executable finite-hull presentation without defining BΨ
through reconstruction. All orbit boxes are nonempty because their own local
support is nonempty, even if every raw box in that orbit is none.

Define the **full comparison** Bfull(H)=`Phase2.orbitBox T F h (κ.toFun H)`;
Bphysical(C)=`BoundingBoxReconstruction.curveBox T F h C`. Then derive

\[
 B_\Psi(O)=B_{\rm full}(\Phi O)
 =B_{\rm physical}((\mathrm{gammaReturnAffectedBijection}).\mathrm{toFun}\,O).
\]

For the first equality, transfer exactness across §4–5 and use uniqueness.
For the second, use D3's `orbit_box_curveBox` and the proved physical coherence.
One can alternatively transfer `curveBox_exact` using the support theorem;
these are proof routes, not alternative definitions.

**Manuscript two-endpoint decoration.** Its β̂(J) includes σ(J) and ε(J).
Our primitive decoration uses ε(J) only. They yield equal hulls on a whole
full/native orbit: σ(J)=ε(f⁻¹J), with f⁻¹J in the same full orbit. S1 coverage
includes that predecessor, including when it is non-Γ. Prove this conversion;
never use S-normalisation as if it preserved the cell coordinate. Both forms
are integer **arc-supporting cell-coordinate** boxes. Real arc extents or a
union of whole physical squares would be different objects; no equality to
a continuous geometric box or half-cell offset is asserted.

## 7. Physical flanking containment — GEO3

For J:ℐ use the accepted independent L(J)=`leftOldFlank J` and
R(J)=`rightOldFlank J`. Define

\[
 P_J(c)=A(LJ,c)\lor A(J,c)\lor A(RJ,c)\lor c=\sigma(J)\lor c=\varepsilon(J),
\]
\[
 \beta^+(J)=\operatorname{Hull}(\beta(LJ),\beta(J),\beta(RJ),
                  \operatorname{point}(\sigma J),\operatorname{point}(\varepsilon J)).
\]

**Full theorem, weaker frame:** for all T,F,h, H:Of and J:ℐ with `[J]_f=H`,
`P_J ⊆ FullNativeSupport H`, hence `Below β⁺(J) Bfull(H)`. No γ, STAR or
non-Γ premise is needed. `final_flanking_predecessor/successor` give
f(LJ)=J and f(J)=RJ, so all three raw segments belong. The old in/start/entry
inverse laws and cell preservation prove ε(LJ)=σ(J); ε(J) supplies the second
site. Each term is in full support. Exact finite hull monotonicity proves the
box containment. Shared/repeated intervals or sites cause no problem.

**Compressed theorem:** additionally W=(T,F,h,γ,star), O:OΨ and `[J]_f=Φ O`
give `P_J ⊆ GammaReturnSupport O` and `Below β⁺(J) BΨ(O)` by GEO1–2.
When oldOwner(J)≠γ, STAR makes both flanks Γ-owned, justifying the companion
terminology. This is a local lower bound; it says neither that β⁺ is the whole
box nor that an entire old companion/Γ/piece survives in this curve.

**Two-piece control.** For accepted `GammaPhysicalExamples` J=I₅,
`two_piece_companion_flanks` gives L=I₃ and R=I₁;
`two_piece_flank_pieces_distinct` proves their Γ pieces differ. The accepted
return table gives Ψ(I₃)=I₁, so they lie in one native Ψ orbit and hence one
actual final curve. The attachment coordinates are (0,1),(0,2). A fresh finite
trace calculation gives β⁺=[−2,0]×[−1,2] and B=[−2,2]×[−1,3], with inclusive
diameters 4 and 5, respectively: strict containment and **equal bin 2**.
The routing/piece claims are existing kernel theorems; these particular
support extrema and the new geometric containment are finite calculation /
new paper proof, not newly kernel verified.

Box equality with this lower bound is equivalent to **all final support cells
being contained in β⁺**, using its already proved lower containment and exact
box minimality. Bin equality is the weaker threshold criterion in §8.

## 8. Incidence, comparator-dependent growth and bins — GEO4

### 8.1 Incidence and the comparator contract

Retain actual `CompanionSite K`, `PieceIncidence P K` and the independent
`PieceComponent` relation. An incidence witness is a site, not a box overlap.
A useful orbit-level witness is

```text
CompanionIntervalIn K O := ∃ J : ℐ,
  ownerOld T F h J = K.val ∧ [J]_f = Φ O.
```

Neither this witness, a common piece component, nor a shared coordinate means
that all of K or a whole Γ piece belongs to O. C1 refutes that inference.
Define `StrictBoxGrowth B0 B := Below B0 B ∧ B0 ≠ B`. The comparator B0 must be
an explicit argument; an incomparable box is not an enlargement.

Valid independent comparators include β(J), β⁺(J), or any named finite-support
box. If using old Γ/K, specify

```text
OldOwnerSupport (K:MarkedOldOrbit T F h) (c:Cell) := ∃ J : ℐ,
  ownerOld T F h J = K ∧ (A(J,c) ∨ ε(J)=c)
OldOwnerBox K := supportBox (OldOwnerSupport K) (direct finite-union proof).
```

These are proposed **material** definitions. Their equality to the corresponding
actual old T-curve support/box is a further finite geometric transfer obligation,
not an existing arbitrary-current box theorem. It can follow by a direct
old-arc partition off/on F, or by C1 on an unswitched frame with proved matching
transport. State and prove that bridge before calling this a physical old box.
For an intermediate piece P, an analogous material support unions A(I.val,−)
and ε(I.val) over all Γ labels with `pieceOf I=P`. Its physical U_D interpretation
likewise needs an explicit current-geometry bridge if used.

Whole retention supplies the missing containment conditions:

```text
WholeCompanionRetained K O := ∀ J : ℐ,
  ownerOld T F h J = K.val → [J]_f = Φ O
WholePieceRetained P O := ∀ I : G,
  pieceOf ... I = P → gammaReturnClass ... I = O.
```

These imply the respective **material** support/box containment by witnesses.
A physical old-companion/piece bound additionally uses the geometric bridge
just described. They do not imply strict enlargement. Complete old Γ retention
is a different condition again. Such comparators are optional extensions;
β⁺ and arbitrary explicit boxes suffice for the core S4 threshold API.

### 8.2 Inclusive dimensions and precise bins

For b=`some B` set

```text
width(b) = Int.toNat (B.xmax - B.xmin + 1)
height(b) = Int.toNat (B.ymax - B.ymin + 1)
diameter(b) = max(width(b), height(b)).
```

For none set all three numerical dimensions to 0; its bin is **absent**.
Validity of B gives positive widths/heights/diameter. These are manuscript
inclusive cell dimensions: `max(xmax−xmin,ymax−ymin)+1`. Some referee prose
calls the non-inclusive coordinate differences “width/height” or “span”; the
formula above fixes the off-by-one convention explicitly.

For a threshold sequence t:ℕ→ℕ, assume t(0)=1, strict increase and unboundedness
when existence/uniqueness of bins or promotion is required. Define

```text
InScaleBin t k b := b ≠ none ∧ t(k) ≤ diameter(b) ∧ diameter(b) < t(k+1)
BinPromotion t B0 B := ∃ k l, InScaleBin t k B0 ∧ InScaleBin t l B ∧ k < l.
```

Dyadic manuscript bins use t(k)=2^k and b-index floor(log₂ D), starting at 0
for D=1. No empty box is assigned to bin 0. It is sufficient initially to
formalise the predicate/unique-bin existence and threshold tests; no Mathlib
or logarithm implementation is required.

For **explicit** nonempty B0≤B and `InScaleBin t k B0`, paper proofs give

\[
 \begin{aligned}
 D(B)&\ge D(B_0),\\
 \mathrm{InScaleBin}(t,k,B)&\iff D(B)<t(k+1),\\
 \mathrm{BinPromotion}(t,B_0,B)&\iff D(B)\ge t(k+1).
 \end{aligned}
\]

The first follows from coordinate inequalities. The second uses the inherited
lower threshold and the definition; the third uses strict/unbounded thresholds
to assign B its unique bin. Promotion implies strict box enlargement and
strict diameter increase under these containment hypotheses. The converses
are false. In dyadic form, promotion occurs iff the **inclusive** x or y
extent reaches 2^(k+1), equivalently a coordinate difference reaches
2^(k+1)−1. One-bin promotion specifically requires
`2^(k+1) ≤ D(B) < 2^(k+2)`; no upper bound follows just from attachment.

### 8.3 Counterexamples, with distinct evidence statuses

1. **Attachment ⇒ strict growth relative to old K: false.** D5a C3 has old T
   equal to blank toggled at {(-1,−1),(0,0)}, F={(-1,0)}, old γ through the W
   entry and K through E. K's box is [−2,1]²; the joined final curve has exactly
   that box. It adds cells (−2,0),(−2,1),(−1,1) to K's cell support, all inside
   the box. K's one interval is wholly retained. All four first returns close
   (maximum length 11); old directed periods are 12 and 4, final 16. **Finite
   calculation**, reproduced here; no accepted C3 Lean geometry certificate.
2. **Attachment ⇒ old Γ box contained in each resulting curve: false.** In
   accepted C1 routing, old Γ's box is [0,1]², while the final curve containing
   Γ label 0 has box [−1,0]×[0,1]. The Γ raw material splits across two final
   orbits. Routing/splitting are **existing kernel theorems**; these boxes are
   **finite calculation**. Containment of a whole old Γ/piece needs retention.
3. **Strict box growth ⇒ diameter increase: false.** C1's old K box
   [−2,0]×[−1,2] and the final curve containing label 2 with box
   [−2,1]×[−1,2] have strict containment but both D=4. This comparator statement
   is **finite calculation**; whole-K retention is not asserted in C1.
4. **Diameter increase or strict box growth ⇒ bin promotion: false even with
   whole retention.** Blank singleton: either old unit-loop box is [0,1]² or
   [−1,0]² (D=2); the joined final box is [−1,1]² (D=3). Both bins are 1.
   Accepted kernel `BoundingBoxExamples.single_boxes` and
   `Phase2.BoxExamples.single_orbit_boxes` certify the final box;
   `GeometricExamples.blank_period_four` supplies the physical old trace.
   Old box identification, diameter/bin arithmetic and transfer to BΨ remain
   **new paper proof / finite calculation**, not new kernel declarations.
5. **Equal bin ⇒ equal box: false.** The two-piece β⁺ versus final box in §7
   gives a physical finite control (D=4 versus 5, both bin 2). The exact condition
   for equal bin is failure to cross the next threshold, not unchanged extrema.
6. **Bin of a hull = max of constituent bins: false.** Singleton cell boxes
   at (0,0),(7,0) each have D=1/bin 0, their hull D=8/bin 3. This is exact
   **paper arithmetic**, also checked as a finite calculation. Coordinate
   extrema are combined globally; constituent diameters/bins lose position.

These disprove the relevant unconditional implications, not the conditional
finite reconstruction. None is asserted to be realised by an actual LLRR lap.

## 9. Theorem-status and adversarial review matrix

All quantifiers range over the carriers fixed in §3 unless a weaker frame is
specified. D=groups in §2 identifies **actual accepted dependencies**. No new
statement below is claimed kernel verified. Stronger-claim attacks refer to
§8 and the independent-definition checks in §§3–6.

| Future declaration / exact quantified target | Hypotheses and proof sketch | Dependencies; status / stronger-claim attack |
|---|---|---|
| `gamma_return_step_cases`: ∀I:G, departure labels are [I.val] if r=1, [I.val,f I.val] if r=2, and terminal is Ψ I | W only; unfold actual time test and apply return value/positivity | A,C; **new paper proof**; fixed Ψ need not have one departure |
| `gamma_return_step_arc_cells`: ∀I:G,c:Cell, (∃a:V.Arc, ReturnArcSupport I a ∧ V.arcCell a=c) ↔ ReturnStepSupport I c | T,F,h,γ,I,c suffice; witness q outside F plus canonical local arc, arcCell_arc; no STAR | C,F; **new paper proof**; equal cells never imply equal arcs |
| `gamma_return_step_label_class`: ∀I:G,k:Fin(r I), [returnStepInterval I k]_f=[I.val]_f | T,F,h,γ,I suffice for the numerical trace; full powers stay in native class, no STAR needed | A,C; **new paper proof**; do not insert an arbitrary point of a block |
| `gamma_return_support_representative`: ∀I,I′:G, I∼ΨI′ ⇒ ∀c, Support([I]) c ↔ Support([I′]) c | W and displayed native premise; quotient soundness | B; **new paper proof**; no physical pullback |
| `gamma_return_departures_cover`: ∀O:OΨ,J:ℐ, [J]_f=ΦO ⇒ ∃I:G,[I]Ψ=O ∧ ∃k:Fin(r I),label I k=J | W; Γ case k=0, non-Γ case actual predecessor and k=1 | A,B,C; **new paper proof**; includes companion labels of zero raw length |
| `gamma_return_support_iff_full`: ∀O,c, GammaReturnSupport O c ↔ FullNativeSupport (ΦO) c | W; both inclusions §4 | A,B,C; **new paper proof**; Γ-only raw support is insufficient |
| `gamma_return_support_finite`, `gamma_return_exchanged_support_nonempty`: ∀O, finite support and ∃c local support | W; finite Γ/departure/trace enumeration; representative and k=0 | A,C; **new paper proof**; no extra affected-curve finiteness premise |
| `finalNativeIntervalBijection`, `final_native_support_iff_D3`: ∀T,F,h,H,c, FullNativeSupport H c ↔ OrbitSupport (κ H) c | Weaker T,F,h only; successor equality, powers, quotient inverse laws | C,D; **new paper proof**; quotient carriers cannot be silently identified |
| `final_native_reconstruction_coherent`: ∀T,F,h,H, D3 reconstruction of κH equals current reconstruction of H | Outside agreement at V is derived, not an extra premise; representatives and quotient induction | B,C,D; **new paper proof**; arbitrary bijections need not coincide |
| `gamma_return_support_reconstruction`: ∀O,c, Support O c ↔ V.CurveSupport (reconstructΨ O).val c | W; support equivalence and coherence | B,D; **new paper proof**; cell equality does not imply arc-set equality |
| `gamma_return_step_box_exact`: ∀I:G, Exact (ReturnStepSupport I) (returnStepBox I) | T,F,h,γ and I suffice for the numerical trace/support; exact finite raw-plus-point hull, no STAR | C,F; **new paper proof**; neither an empty raw segment nor a fixed Ψ label erases the site |
| `gamma_return_box_exact`, `gamma_return_box_on_exact`, `gamma_return_box_enumeration`, `gamma_return_box_representative`, `gamma_return_box_nonempty`: ∀O, Exact Support O BΨ O; any covering Γ lists yield the same hull; I∼ΨI′ ⇒ BΨ([I])=BΨ([I′]); BΨ O≠none | W, coverage for list theorem and native premise for representatives; direct finite exact-family proof | C,F; **new paper proof**; empty raw boxes do not make the orbit box empty |
| `gamma_return_box_full`, `gamma_return_box_physical`: ∀O, BΨO=Bfull(ΦO)=curveBox(reconstructΨ O) | W; support transfer and exact uniqueness | B,D,F; **new paper proof**; definitions precede geometry bridge |
| `gamma_return_box_two_endpoints`: ∀O, end-only and two-endpoint hulls agree on the expanded orbit | W; σ(J)=ε(f⁻¹J), coverage and inverse native invariance | B,C,F; **new paper proof**; S alone need not preserve coordinates |
| `left_flank_end_cell`: ∀T,F,h,J:ℐ, ε(LJ)=σ(J) | No γ/STAR; incoming end, opposite-entry cell and old pairing inverse preserve the start cell | C,E; **new paper proof**; this is not cell preservation by S |
| `full_final_flanking_support`, `full_final_flanking_box`: ∀T,F,h,H,J, [J]_f=H ⇒ P_J⊆FullNativeSupport H and β⁺J≤Bfull H | No γ/STAR; physical flank identities and ε(LJ)=σ(J) | C,D,E,F; **new paper proof**; no entire old box follows |
| `gamma_return_flanking_support`, `gamma_return_flanking_box`: ∀O,J,[J]_f=ΦO ⇒ P_J⊆Support O and β⁺J≤BΨO | W and membership; preceding result/GEO1–2. Companion reading adds oldOwner(J)≠γ | A,B,E,F; **new paper proof**; opposite flanks may be in distinct pieces |
| `retained_owner_box_below`, `retained_piece_box_below`: ∀K/P,O, whole-retention predicate ⇒ material box≤BΨO | W plus explicit retention; each material witness belongs. Physical interpretation adds the old/current geometry bridge | C,F; **requires additional hypothesis**; C1 refutes automatic retention |
| `inclusive_dimensions_positive`: ∀B:BoundingBox, 0<width(some B) ∧ 0<height(some B) | Valid coordinate inequalities supplied by the existing box type; Int.toNat preserves these positive differences | F; **new paper proof**; none is excluded, not assigned positive dimensions |
| `scale_bin_exists_unique`: ∀t,b with t(0)=1, strict increase, unboundedness and b≠none, ∃!k, InScaleBin t k b | Least index j with D(b)<t(j), then k=j−1; positivity excludes j=0, monotonicity proves uniqueness | New finite Nat arithmetic; **requires additional hypothesis** on thresholds/nonempty b; empty boxes have no bin |
| `inclusive_diameter_monotone`: ∀B0,B, Below B0 B ⇒ D(B0)≤D(B) | Boxes only, no Truchet/STAR; coordinate inequalities | F; **new paper proof**; strict inequality does not follow |
| `bin_equal_iff_threshold`, `bin_promoted_iff_threshold`: ∀t,k,B0,B with threshold conditions, nonempty B0≤B and InScaleBin t k B0, equal bin iff D(B)<t(k+1), promotion iff t(k+1)≤D(B) | Explicit comparator/containment/bin/threshold premises; §8.2 | F plus new finite arithmetic; **requires additional hypothesis**; strict growth alone is insufficient |
| `bin_promotion_implies_strict_growth`: same frame, promotion ⇒ StrictBoxGrowth B0 B | Containment and nonempty comparator; unequal bin forces different diameter/box | Previous row; **new paper proof**, converse **false** by blank singleton |

## 10. Fresh finite physical checks and manuscript reconciliation

A new standard-library-only analysis script is retained in ignored
`.lake/phase3_D5b5a/20261015T184815Z/geometry_controls.py` and results in
`geometry_controls.json`; static box/threshold arithmetic is checked separately
in `arithmetic_controls.json`. The physical script implements only the eight frozen `Tile.mate`
entries, checkerboard blank tiles, `cross`, exact old first returns, physical
old/final closed walks and independent permutation enumeration. It checks every
port return, matching involutivity/entry flip, STAR, both non-Γ neighbours,
return tables, equality of expanded/actual cell sets and each flanking lower
box. All loops close within the 4096 guard; no unclosed case is accepted.
These are **finite calculations**, not newly formalised theorems.

Boxes below use (xmin,xmax,ymin,ymax), not referee scripts' different tuple
order. The six accepted routing controls reproduce their exact return tables
and orbit counts; the new geometry values have the status just stated.

| Frame / Γ native labels per orbit | Reconstructed cell box | D / dyadic bin |
|---|---|---|
| Blank singleton {0} | [−1,1]×[−1,1] | 3 / 1 |
| Shared-old singleton {0}; {1} | [0,1]²; [−1,0]² | 2 / 1 each |
| Adjacent, including empty label 3, {0,3} | [−1,2]×[−1,1] | 4 / 2 |
| C1 {0}; {2} | [−1,0]×[0,1]; [−2,1]×[−1,2] | 2 / 1; 4 / 2 |
| Three-site {0}; {2}; {4} | [−1,0]×[0,1]; [0,1]×[1,2]; [−2,2]×[−1,3] | 2 / 1; 2 / 1; 5 / 2 |
| Two-piece {0,3,1,4} | [−2,2]×[−1,3] | 5 / 2 |
| D5a C3, Γ seed W | [−2,1]² | 4 / 2; unchanged from old K |

The accepted all-empty square and shared-cell/different-arc examples remain
additional kernel controls of D3's local-cell convention. They are not silently
assumed to supply a marked-Γ STAR frame without checking it.

Manuscript correspondence: §12gm P1/P3 supplies the decorated interval word;
§12gn/referee4 §3.2 removes the factor of two on native interval labels. GEO1
expands each compressed letter back to its actual one/two departure labels.
P5's **body**, including companion segment and two site cells, is the GEO3
bound. The loose header's flank-only version and its equality wording are not
used. Referee4 §2.5's “across a power of two” is exactly §8.2, with inclusive
lengths made explicit. Referee4's same-site same-piece statement concerns the
two Γ flanks at one Single site; it does not concern the two opposite ends of
one companion interval. Its “max over the word” must mean coordinate extrema,
not a maximum of individual interval diameters or bins.

Open/review choices: confirm this half-open decoration as the public primitive;
choose supportBox or its equal finite-hull presentation as the public box;
decide whether optional full arc-set/old-owner/intermediate geometry bridges
are needed in the first implementation; and choose threshold predicates versus
a total optional-bin function. None blocks the finite GEO1–3 paper proofs.
No stronger STAR, retention or topology condition is needed for those proofs.

## 11. Verification boundary and stop

Only this file and `phase3_D5b5a_implementation_plan.md` are new non-ignored
project files. All accepted files are immutable. The accepted-file count is
**2,567**, derived by merging D5b.4c-b's frozen 1,887-path manifest (with its two
already authorised updates), its 679 new-file hashes and its completion record.
It is not inferred from the untracked-file count. At entry there are 871 tracked
and 1,696 accepted untracked files, with empty tracked/staged diffs.

Preflight and both fresh current audits (before and after drafting) passed
into ignored locations, each including 32 main and 59 archived read-only
commands. Exact accepted inventory totals remain unchanged. Final preservation
results and document hashes are recorded in the implementation plan's
verification section and the ignored completion record. No proposed
geometric theorem is counted as kernel verified by these baseline checks.
**Stop for mathematical review after D5b.5a. No D5b.5b or later work begins.**
