# Phase II D0 — Interval-permutation mathematical specification

2026-10-11. **Specification for review; D1 has not begun.** The construction and arguments below are mathematical proposals, not new kernel-accepted Lean theorems. Existing declarations explicitly identified as A–C2 results retain their archived verification status.

## 1. Decision and scope

The corrected §12gm construction is available canonically from the **geometrically labelled** skeleton. A surviving segment has one exit start and one entry end. Identifying it with its entry end conjugates the interval successor to the restriction of `Q = S ∘ R` to entry ports. It does not descend the full permutation Q through the unoriented S-edge quotient.

For an interval I, write `end(I)` for its entry endpoint and `start(I) = S(end(I))` for its exit endpoint. The proposed definition is

$$
\boxed{\widehat Q(I)=\operatorname{edge}_S(R(\operatorname{end}(I)))
       =\operatorname{edge}_S(S(R(\operatorname{end}(I)))) .}
$$

The first expression selects the segment starting at the new arc's exit; the second selects the same segment by its entry end. The one-orbit-per-affected-curve correspondence follows from this definition and A's connectivity normal form; it is not an input to the definition.

This settles I3's factor-of-two convention at specification level. It does not implement the correspondence, formalise an LLRR lap, or identify affected classes with `Born° ⊔ {Γ}`. The bare abstract matching pair does not select a canonical direction. The required geometric entry/exit information is already present, with its matching compatibility proved in C2.

The archived baseline is commit `c47a5eae91281790758b73ae1269d6a3f1386300`, annotated tag `truchet-lean-v1.0-A-C2`. D0 takes place on `phase2-interval-permutation`. The archived [release-integrity note](release_integrity_note.md) remains unchanged, including its authorised two-space source-hash exception. No further exception is introduced.

## 2. Carriers, independent geometry and assumptions

Let T be any `Configuration`, F any `ExchangedCells`, M = `F.size`, and

$$h:\operatorname{SegmentExtraction.Terminates}(T,F).$$

F already supplies a finite list of distinct integer cells. Termination means every port trajectory, after crossing out of its F-cell and following old unchanged arcs, eventually returns to F. The existing `finite_affected_implies_termination` is a sufficient alternative premise. Do not replace h by finite rotor support, universal curve closure, an LLRR orbit, or the desired reconstruction result.

Set U = `F.switchConfiguration T`, P = `F.Port`, S = `SegmentExtraction.matching T F h`, R = `GeometricSkeleton.repairingMatching T F`, and G = `GeometricSkeleton.graph T F h`. Function composition acts right to left. Thus `Q(p) = S(R(p))` and `Qinv(p) = R(S(p))`.

| Object | Exact representation | Cardinality / meaning |
|---|---|---|
| Port P | Cell-side half-edge `(x,s)`, with x in F and s one of four sides | 4M; two labels sharing a midpoint remain distinct |
| Segment edge | `S.Edge = Quotient S.edgeSetoid`, where p is equivalent to q iff p=q or S(p)=q | 2M, including empty segments |
| Actual geometric segment | `SegmentExtraction.GeometricSegment T F` | A surviving half-edge connectivity class containing a port; bijective with S-edges |
| Repair edge | `R.Edge` | 2M actual new internal arcs at F |
| Skeleton component | `G.Component` | Quotient by paths using tagged S and R edges |
| Full orbit | `G.OrbitClass` for A's independently defined Q-iterate relation | Two distinct full orbits per skeleton component |
| Orbit pair | `G.OrbitPair` | An unordered S-exchanged pair of full Q-orbits |
| Target curve | `F.AffectedComponents U` | Independently defined U-curve class meeting F |

The interval carrier for the first implementation should be `𝓘 := S.Edge`. Transport to actual geometric segments through `SegmentExtraction.segmentEdgeBijection T F h`; do not create a second extraction algorithm or identify intervals by their cell supports. Two different intervals can have the same box, and distinct arcs can occupy the same cell.

Already verified: `PerfectMatching` is a fixed-point-free involution; `PerfectMatching.Edge` is its two-element endpoint quotient; `AlternatingGraph` keeps S/R edge tags; `componentOrbitPairBijection` identifies components with orbit pairs. B1 proves port and segment cardinalities and `segmentEdgeBijection`. B2 proves `Reconstruction.reconstructionBijection`. These definitions precede the proposed interval permutation.

## 3. Canonical entry/exit convention

Use precisely `TruchetOrientation.isEntry (F.global p)`. For cell `(x,y)`:

| Cell parity | Entry sides | Exit sides |
|---|---|---|
| x+y even | north, south | east, west |
| x+y odd | east, west | north, south |

North/south name the horizontal boundary edges; east/west name the vertical boundary edges. This agrees with THEOREM Step 2 and corrected §12gm §0, rather than choosing a direction independently on each curve. The rule is fixed by the lattice parity convention, independent of T's tile value and of exchange order.

Write χ(p) for this Boolean, E = `{p : P // χ(p)=true}`, and X = `{p : P // χ(p)=false}`. The archived library proves:

- `TruchetOrientation.cross_entry`: crossing a cell edge reverses χ.
- `TruchetOrientation.internal_entry`: either physical tile's internal matching reverses χ.
- `TruchetOrientation.segment_entry`: the extracted S reverses χ, under h.
- `GeometricSkeleton.repairing_is_new_arc`: the local R is U's actual internal arc matching.

Consequently S, R and `SequentialRepairing.localMatching T F` all exchange E and X. Q and Qinv both preserve each class. E and X have 2M elements; the restriction `Q_E` is a bijection with inverse `Qinv_E`. The restrictions and their cardinality declarations still need to be packaged and proved in D1; the underlying flip identities are already kernel accepted.

An unoriented S-edge has **exactly one** entry endpoint. Define the normalization

$$n(p)=\begin{cases}p&\chi(p)=\mathrm{true},\\S(p)&\chi(p)=\mathrm{false}.\end{cases}$$

S flips χ and is involutive, so `n(S(p)) = n(p)` and χ(n(p))=true. Thus n descends to a map `e : 𝓘 → E`. Its inverse is `j(p)=edge_S(p)`: `j(e(I))=I` and `e(j(p))=p`. This is a quotient lift of an invariant normalization, not a choice of representatives or a choice of component orientation. The old extraction may be noncomputable because of the existing termination interface; that does not introduce arbitrary orientation choices.

Define `end(I)=e(I).val` and `start(I)=S(end(I))`. Physical surviving arcs run from the exit start to the entry end, following the consistently oriented frozen tiling. An empty segment still has these two distinct endpoints across a shared midpoint. No arc has to be present to orient its two labels.

Without the lattice labels or an explicitly supplied compatible χ, a bare pair S,R provides only two interchangeable alternation classes per component. Reflection of a tagged alternating cycle can exchange these classes and reverse its interval traversal. There is no specified canonical oriented successor in that abstract data. D1 should expose χ and its two flip laws as the hypotheses of any generic helper; the concrete application derives them from the archived geometry.

## 4. Why quotienting full Q fails

The tempting rule `[p]_S ↦ [Q(p)]_S` requires `[Q(p)]_S = [Q(S(p))]_S` for every p. Since Q is injective and p≠S(p), the two images cannot be equal as ports. Their S-edge classes coincide exactly when

$$Q(S(p))=S(Q(p)).$$

For Q=S∘R this is `S R S = R`, equivalently `S R = R S`. Because `Q⁻¹=R S`, it is also equivalent to `Q²=id`. This condition is not part of the verified skeleton hypotheses. In a finite alternating component it allows only the short cases with at most two segment edges. Entry/exit compatibility alone does not imply it.

An explicit abstract counterexample on eight ports is

$$S=(0\ 1)(2\ 3)(4\ 5)(6\ 7),\qquad
R=(1\ 2)(3\ 4)(5\ 6)(7\ 0).$$

Both matchings exchange even entry labels with odd exit labels. Yet 0 and 1 represent the same segment, while `Q(0)=6` and `Q(1)=3` represent different segments `{6,7}` and `{2,3}`. This is a finite matching counterexample, not a claimed legal lattice realisation or a new Lean theorem. It demonstrates the obstruction even in the presence of a compatible bipartition.

The relevant quotient that A already supports is **on full Q-orbit classes**, by the induced S-exchange of those classes. It gives `OrbitPair`. This is different from quotienting ports by S and trying to descend Q itself. A's reflection relation `S Q S = Q⁻¹` explains why S exchanges whole Q-orbits while generally failing to commute with Q on ports.

## 5. Definition, well-definedness and bijectivity of the successor

Define the proposed bijection by conjugacy of explicitly constructed maps:

$$\widehat Q=j\circ Q_E\circ e,\qquad
\widehat Q^{-1}=j\circ Qinv_E\circ e.$$

Equivalently, `Q̂(I)=edge_S(R(end(I)))`. R takes the entry end to an exit of the same F-cell. The segment starting there is uniquely its S-edge. Its entry end is S(R(end(I))), proving

$$e(\widehat Q(I))=Q_E(e(I)).$$

The uniqueness and quotient invariance of e prove well-definedness. Qinv is the inverse of Q, and both preserve E, so the displayed inverse satisfies both inverse laws. This proves bijectivity on paper without appealing to curve reconstruction, orbit counts, or a selected curve per interval.

Let `s : 𝓘 → X` identify an interval with its exit start. Starting at s(I), following its surviving segment and then the new arc gives `R(S(s(I)))`, the next interval's exit start. Thus

$$s\circ\widehat Q=Qinv_X\circ s,\qquad
S\circ Q_E=Qinv_X\circ S.$$

Q on exits therefore describes the **reverse** interval traversal. It has the same orbit sets as its inverse, but is not the manuscript's forward successor under start labels.

| Construction | Status and direction |
|---|---|
| Q restricted to entry ends | Correct forward operation; conjugate to Q̂ by e |
| Full Q descended through the S-edge quotient | Generally ill-defined; would require S and R to commute |
| Segment then new local arc, using exit starts | Correct forward operation; `R∘S = Qinv` restricted to X |
| New local arc then segment, using entry ends | Correct forward operation; `S∘R = Q` restricted to E |
| Traversal induced from an unoriented alternating cycle | Needs its geometric orientation and the comparison above; selecting one of its two Q-orbits without justification is insufficient |

For old arcs `a→b` and `c→d`, with a,c entries, the complementary new arcs are `a→d` and `c→b`. An interval ending at a is followed by the interval starting at d, and one ending at c by the interval starting at b. This is referee4's unified rule (§3.1), and exactly §12gm P3:

- Singly passed site: `Γ_(v−1) → K_j` and `K_(j−1) → Γ_v`.
- Doubly passed cell: `Γ_(t−1) → Γ_(t′)` and `Γ_(t′−1) → Γ_t`.

The unified rule needs no Γ/companion labels. Its interpretation by those labels requires the separate lap/site structure. Cyclic visit indices have no distinguished starting index in D1. If two flanking intervals coincide, their common interval is retained once as a carrier element; no assumption r>1 is imposed.

### Empty segments, parallel edges and the zero case

For `cross(F.global p)=F.global q`, B1's `empty_segment_endpoint` gives S(p)=q. χ flips across this crossing, so the empty S-edge has a unique entry end and receives the same successor definition. Its **raw** C1 support and box are empty. Its interval label is never removed.

If S(p)=R(p), the S and R incidences remain distinct parallel edges. A proves two singleton Q-orbits on their two ports. The component has one interval I, and `Q̂(I)=I`: its fixed-point orbit counts as one curve. Empty segments and parallel S/R edges are separate cases; an empty segment crosses between adjacent F-cells, whereas R stays within one cell.

For F empty, P, E, X and 𝓘 are empty, and Q̂ is the unique empty bijection. Its orbit set and the affected-component set are empty. No origin subtraction is available. The intended general theorem does not require M>0.

## 6. Orbit correspondence and the factor of two

Define interval orbits from Q̂ itself: `I ~ J` iff there exist natural m,n with `Q̂^m(I)=Q̂^n(J)`. Fixed points are included. This is the same common-forward-iterate convention as A's `Orbit`; it is not defined using skeleton connectivity.

Conjugacy implies that this relation corresponds exactly to Q_E-orbits. For entries p,q, the archived theorem `connected_iff_two_orbits` states

$$G.Connected(p,q)\ \Longleftrightarrow\ G.Orbit(p,q)\ \lor\ G.Orbit(S(p),q).$$

The second alternative is impossible: S(p) is an exit, q is an entry, and Q iterates preserve χ. Therefore two entries lie in the same G-component exactly when they lie in the same Q_E-orbit. Every G-component contains an entry: normalize any of its ports, using its S-edge if necessary. This proves an entry-orbit/component bijection by quotient lifting; no finite-cycle traversal choices are needed.

Consequently the missing intermediate equivalences are

$$\operatorname{Orbits}(\widehat Q)
\cong\operatorname{Orbits}(Q_E)
\cong G.\operatorname{Component}.$$

Each component has exactly one entry orbit and one exit orbit; S exchanges them and reverses their traversal. Entry-orbit classes also correspond bijectively to A's `OrbitPair`. For finite P, with all fixed points counted,

$$c(Q)=2c(Q_E)=2c(\widehat Q),\qquad c(G)=c(\widehat Q).$$

Compose the new interval-orbit/component bijection with the **existing** `Reconstruction.reconstructionBijection T F h` to obtain

$$\boxed{\operatorname{Orbits}(\widehat Q)
\cong F.\operatorname{AffectedComponents}(F.\operatorname{switchConfiguration}(T)).}$$

Its hypotheses are exactly T, finite duplicate-free F, and h. No stronger finiteness, planarity, origin, lap parity, nonblankness or retention hypothesis is needed. Generic oriented-matching bijections need only the matching laws and χ-flip laws; finiteness is used for numerical counts.

P4 must distinguish full-port orbit pairs from entry or interval orbits. Write pieces as the Γ-interval orbits of Q̂_D, not literal full Q_D-orbits; similarly use Q̂ restricted to a hypergraph block for one-orbit-per-curve counts. D0 does not alter manuscript wording. This resolves the model ambiguity while leaving the P4 locality theorem as a future proof obligation.

The additional identity `c(Q̂)=#Born°+1` is conditional on a separately established lap interpretation identifying the affected classes with `Born° ⊔ {Γ_(i+1)}` and providing a participating origin class, on the appropriate M≥1 branch. Do not supply that population identity as an assumption in place of proving the general reconstruction bijection.

## 7. Geometric decorations transferred from C1

Let `g(I)=(segmentEdgeBijection T F h).toFun I`. Retain

$$\operatorname{Supp}(I)=\operatorname{SegmentGeometry.Support}(T,F,g(I)),\qquad
\beta(I)=\operatorname{SegmentGeometry.box}(T,F,h,g(I)).$$

These are arc-supporting **integer cell coordinates outside F**, not historical visited cells, filled tile squares or analytic quarter-circle extrema. `OptionalBox` represents an empty raw support by `BoundingBox.empty`; an empty segment is not replaced by a point box.

For an interval orbit O let C_O be its skeleton component under D2, and let `A_O` be its actual affected new curve under B2. Define the associated exchanged-cell support by

$$X_O=\{\operatorname{arcCell}(\operatorname{exchangedArc}(r)):
r\in R.Edge,\ \operatorname{exchangedClass}(r)=C_O\}.$$

These are precisely `GeometricSupport.ExchangedSupport T F h C_O`. Only the particular R-arcs belonging to C_O contribute. Projecting arcs to cells can produce overlap between two different curves; sharing a cell never identifies those curves or their interval orbits.

The proposed undecorated transfer statement is

$$\boxed{B(A_O)=\operatorname{Hull}\bigl(\{\beta(I):I\in O\}
\cup\{\operatorname{point}(x):x\in X_O\}\bigr).}$$

Here Hull means the least optional integer box enclosing the contributions, not literal set union of rectangles or an arithmetic sum. Implement it through a finite exhaustive list, allowing harmless repetitions as in C1.

The manuscript's combined decoration is

$$\widehat\beta(I)=\operatorname{hull}\bigl(\beta(I),
\operatorname{hull}(\operatorname{point}(\operatorname{cell}(start(I))),
\operatorname{point}(\operatorname{cell}(end(I))))\bigr).$$

Both endpoints belong to C_O when I∈O. Conversely, every R-edge in C_O has an entry endpoint; its S-edge lies in O. Hence X_O equals the union of the start/end cell contributions of O (indeed entry ends alone cover the R-edge cells). This gives

$$\boxed{B(A_O)=\operatorname{Hull}\{\widehat\beta(I):I\in O\}.}$$

The proof should transfer `GeometricSupport.SegmentIn` to interval-orbit membership, use `support_decomposition` and `exchangedSupport_ports`, and finish with `BoundingBox.exact_family`, `exact_hull`, and `exact_unique`, or compare directly with `BoundingBoxReconstruction.bounding_box_reconstruction`. No new extraction, arc decomposition or geometric reconstruction proof is needed. The extra work is reindexing and endpoint coverage.

The combined decoration can be nonempty when the raw interval is empty. This is deliberate: it includes the new arcs' F-cell contributions and retains all-F reconstructed curves. It does not redefine the raw segment box.

### Strict box growth, diameter growth and bin thresholds

For a nonempty integer box with extrema, define the manuscript's inclusive diameter and bin on paper by

$$D(B)=1+\max(x_{max}-x_{min},y_{max}-y_{min}),\quad
b(B)=\lfloor\log_2 D(B)\rfloor.$$

These functions are not in the archived formal library. D0 does not formalise bins or promotion.

Strict box enlargement need not increase D: adding (0,1) to support {(0,0),(9,0)} enlarges the box but leaves D=10. Increasing D need not increase b: D=5 and D=6 both have bin 2. D=3→4 does cross a bin threshold. These are integer support examples, not claims of legal retained-companion realisations.

If a nonempty reference box B₀ is contained in B and k=b(B₀), then `b(B)=k` iff `D(B)<2^(k+1)`, and `b(B)>k` iff `D(B)≥2^(k+1)`. In terms of the raw coordinate span, the threshold is **2^(k+1)−1**, because D includes the extra one. An empty raw interval box has no bin under this convention; the endpoint-decorated reference or β⁺ must be nonempty before applying the criterion.

The corrected P5 lower bound β⁺ includes the companion interval's box, both flanking Γ-interval boxes and both site cells. Its equality criterion concerns crossing a diameter threshold, not unchanged box extrema. Whole retention and the flanking inclusion need additional interval/site results; the C1 hull theorem alone is not P5.

## 8. Proposed theorem interfaces for D1–D3

The names below are proposed, and their types are specification notation rather than compiled declarations. `IntervalOrbitClass` is the quotient of the native Q̂ iterate relation. All concrete rows take T,F,h unless stated otherwise.

| Proposed result | Statement / purpose | Existing ingredients |
|---|---|---|
| `repairing_entry`, `old_pairing_entry` | R and R_old flip χ | `internal_entry`, `repairing_is_new_arc`, `localMatching` |
| `product_entry`, `inverse_entry` | Q and Qinv preserve E/X | S/R flip laws and inverse identities |
| `intervalEntryBijection` | `Bijection S.Edge EntryPort`; unique entry end | `edge_eq_iff`, `edge_mate`, `segment_entry` |
| `entry_port_cardinality` | `HasCardinality EntryPort (2*F.size)` | `segment_edge_cardinality`, the preceding bijection |
| `segmentPermutation` | `Bijection S.Edge S.Edge` with the displayed successor and inverse | Restricted Q/Qinv, `intervalEntryBijection` |
| `segment_successor_end`, `segment_successor_start` | End conjugacy to Q_E; start conjugacy to Qinv_X | Definitions and involutions |
| `interval_power_end` | `end(Q̂^n I)=Q^n(end I)` | Induction, conjugacy |
| `entry_orbit_iff_connected` | On entries, native Q_E orbit iff G-connected | `connected_iff_two_orbits`, parity invariance |
| `intervalOrbitComponentBijection` | `Bijection IntervalOrbitClass G.Component` | Quotient lifting, previous relation equivalence and entry coverage |
| `intervalOrbitPairBijection` | `Bijection IntervalOrbitClass G.OrbitPair` | Previous result composed with `componentOrbitPairBijection` |
| `intervalOrbitAffectedBijection` | `Bijection IntervalOrbitClass (F.AffectedComponents U)` | Previous component result composed with B2 |
| `interval_orbit_count`, `full_orbit_count_twice` | c(Q̂)=c(G); c(Q)=2c(Q̂), fixed points included | Finite cardinalities and orbit-pair fibres |
| `segmentIn_iff_intervalOrbit` | g(I) belongs to C_O iff I belongs to O | `segmentIn_edge`, D2 |
| `exchangedSupport_interval_endpoints` | X_O equals the endpoint cells of orbit intervals | `exchangedSupport_ports`, R-edge entry coverage |
| `interval_box_reconstruction` | Raw β plus X_O point hull equals actual curve box | Archived C1 reconstruction and exactness |
| `decorated_interval_box_reconstruction` | Hull of β̂ over O equals actual curve box | Previous statement, endpoint support equality |

The old-pairing and intermediate-tiling versions use the same S and e with `R_U=SequentialRepairing.localMatching U F` and `AgreeOutside T U F`. Compose with `SequentialRepairing.intermediateBijection` for the curve target. Keep the fixed full F carrier; do not silently replace it by a partially switched subset.

## 9. Later switch and hypergraph claims: dependency classification

Classification numbers: **1** direct consequence of the verified A–C2 library; **2** new finite combinatorics/algebra or reindexing; **3** additional planar/geometric topology; **4** additional LLRR dynamical/site/population structure; **5** formulation still ambiguous or superseded. Multiple entries separate the general statement from its manuscript interpretation.

| Claim | Classification | Dependency and limitation |
|---|---|---|
| 4M ports, 2M extracted segments, empty segments, tagged parallel edges, full orbit pairs | 1 | Already proved; no new curve interpretation |
| Unique canonical entry end, interval bijection, one orbit per affected curve | 2 built on 1 | New packaging and orbit relation proof; no planar or LLRR premise |
| Interval-orbit boxes and β̂ hull | 2 built on 1 | Transfer C1 after D2, not a second geometric proof |
| Physical local ±1 law, full-F ledger and independent join/split totals | 1 | C2 already proves these; interval-cycle presentation requires D2/D4 |
| τ_x=(a c)(b d), commuting local factors, Q=Q_old∘∏τ_x | 2 | Four-side tile computation plus finite permutation algebra; no new topological premise |
| Restricted τ_x as one entry transposition; interval switch σ_x | 2 | σ_x=e⁻¹(τ_x restricted to E)e exchanges the two incoming intervals ending at x |
| Uniform interval routing at a physical switch | 2 built on 1 | New interval statement of the tile table; Γ/companion names are not required |
| Γ-visit/companion-site indexing, s₁/s₂, and actual D subset | 4 | Not supplied by an arbitrary affected skeleton; a separate lap interpretation is required |
| D-only pieces and q=1+s₂−2j_D | 2 with a 4 bridge for LLRR | Apply finite transposition counting to a designated single old orbit and D; participant identification remains necessary |
| Both flanking intervals at a singly passed site lie in one D-piece | 2 with labelled-site input | Derive from an unchanged successor link at that site, not from empirical frequencies |
| Companion/piece incidence, hypergraph components and invariant interval blocks | 2 | Define incidence from reviewed old labels/D-pieces and prove stability; an H-component can contain several final orbits |
| Global hypergraph incidence equals LLRR attachment data | 4 | Requires the unformalised lap/visit/companion bridge |
| Hypergraph blocks partition intervals and half-edges, but can share F-cells | 2 built on 1 | Retain arc-level ownership before projecting to cells; never assert cell disjointness |
| Finite affected-curve/bin histogram additivity over invariant blocks | 2 after a bin definition | Counts can be summed because orbits partition; hulls are joins |
| E_k, A_k, Born° and origin-corrected population additivity | 4 plus 2 | Need population eligibility, origin participation/selection and a consistent local subtraction convention |
| Whole-companion retention/flanking support bound | 2 for a designated old component; 4 for the lap interpretation | Needs local interval routing, old support and sites, including empty intervals |
| Same-side chords do not cross, Ω-boundary/Jordan arguments | 3 | No analytic embedding, Jordan theorem or side-of-curve API in A–C2 |
| Every D chord is noncrossing/every D exchange splits | 5: superseded and refuted | Corrected refs allow opposite-side crossings and self-surgery joins; do not plan this theorem |
| Strict enlargement implies bin promotion or exactly one octave | 5: invalid formulation | Threshold is necessary; one-octave concentration requires further dynamical/statistical input (4) |
| “No finer additivity than κ even in principle” | 5 until the allowed contributions are specified | A hull is not a sum, but final-orbit partitions trivially refine κ for counting; no universal impossibility/minimality theorem follows |

For D4 use `τ_x(p)=p` outside x, and the side-opposite port at x inside x; the complementary physical tile table must prove this equals the local `R_old∘R` factor. This definition is independent of Γ. Distinct cells have disjoint port supports. On interval indices, σ_x swaps the two intervals **ending** at x; end labels make these supports disjoint as well. Proposed factorisation: `Q̂_new=Q̂_old∘∏σ_x`, and likewise for partially exchanged full-F tilings. The finite product and transposition theorems are new work, even though the physical ledger is already proved.

For the manuscript-shaped D5 input, designate a nonempty old Γ interval orbit and require that every F-cell has at least one of its two old arcs on Γ. Define D by both old arcs lying on Γ; at every remaining cell exactly one old arc belongs to Γ and the other belongs to a designated companion. Companion/site labels must be recovered from these old arc memberships, with every relevant site accounted for. This participant condition is additional reviewed input for D5, not a consequence of arbitrary termination and not a new assumption of D1–D4. Its validity for the actual LLRR exchanged set needs the dynamical bridge.

For those data the natural finite attachment object is a bipartite incidence graph of D-pieces and designated companions, equivalent to the manuscript hypergraph. Its components describe unions preserved by the local factors. Invariance does not assert that each such union is a single final interval orbit. An “exact connectivity” theorem must specify whether it means incidence connectivity, connectivity generated by the separate permutation factors, or final Q̂-orbits; those are not interchangeable.

## 10. Manuscript correspondence and remaining review questions

| Reference | Adopted reading / D0 disposition |
|---|---|
| §12gj v2 §0/S1/S4; §12gk | Half-edge ports and all 2M segments, including empty ones; preserve tagged edges |
| §12gl permutation question; §12gm P1 | Full Q has two orbits per component, including fixed points; A already verifies this |
| §12gm corrected §0; §12gn entry/exit repair | Canonical geometric bipartition; C2 already supplies its compatibility laws |
| §12gm P3 and final answer; referee4 §§3.1–3.2 | Segment end is entry; successor is the segment starting at R(end); conjugate to Q_E |
| §12gm P4; reconciliation I3 | Full Q “orbits are pieces” needs orbit pairs or entry/interval restriction; corrected definition proposed here |
| §12gm P2; reconciliation I6 | All intermediate representations keep full F and the original extracted S |
| §12gm P5; reconciliation I5 | Integer cell boxes, inclusive diameter and exact power-of-two threshold; β⁺ includes own interval and site cells |
| Reconciliation I8 | D1–D5 are new obligations; referee proofs/enumerations are not Lean verification |

Remaining ambiguities to review, without changing the references:

1. P4 still uses full-Q orbit wording despite the corrected entry convention. Agree that Phase II uses Q̂/entry orbits throughout its piece and block statements; retain Q/orbit pairs when discussing 4M ports.
2. The identity of the origin and `Born°` remains outside the library. Origin selection follows the corrected midpoint/segment cases, not an arbitrary port of an origin cell. Restrict D1–D3 to affected classes.
3. The referee report's global `E_k=Σκ E_k(κ)−originIndicator` and the manuscript's `E_k=Σκ E_k(κ)` agree only if local E_k(κ) already excludes the origin in its unique block. Fix that definition before population additivity is formalised.
4. The blind derivation's P5(d) says a coordinate “span” reaches a power of two. If span means raw `max−min`, that wording is off by one. The exact D-threshold in P5(b), adopted above, is unambiguous; distinguish raw span from inclusive diameter explicitly.
5. “No finer additivity” needs a specified class of input decompositions or companion contributions. Do not turn that phrase into a universal theorem from the nonadditivity of box hulls.
6. The v1 headings beside corrected v2 bodies and superseded midpoint expressions are historical editorial issues. The corrected body and §12gn/referee4 decisions take precedence.

There is no remaining obstruction to the **specified general interval permutation** under T,F,h. The open questions concern later manuscript interpretations and theorem scope, not the canonical entry-end construction.

## 11. Evidence and source register

Before branch creation, HEAD and the annotated tag resolved to the archived commit, the tree was clean, and every one of the 106 archived files matched its committed bytes. `lake build` and `sh scripts/verify.sh` passed: 35 jobs, 36 scanned Lean files, 738 named signatures and 1,552 dependency records. The inventories and generated statement checks matched frozen C2 byte for byte. D0 changes only this specification and its [implementation plan](phase2_D0_implementation_plan.md); verification logs are in the ignored `.lake/phase2_D0_verification/` area.

Authoritative material read, with current source locations:

- [MECHANISM §§12gj–12gl](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17611), lines 17611–17838; [§12gm corrected body](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17839), lines 17839–17951; [§12gn](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17953), lines 17953–17975.
- [Referee4 report](/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_report_2026-10-11.md:115): entry proof repair §§2.2–2.3, shared-cell/threshold corrections §§2.4–2.5, segment construction §§3.1–3.3, chord correction §4 and origin/additivity clarification §5.
- [Referee4 blind derivation](/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_blind_derivation_2026-10-11.md:16): Lemma 0 and P1(e), P2–P4, P5(b)/(d). The report's `BLIND-DERIVATION.md` shorthand is represented by this accessible dated derivation.
- [THEOREM Step 2](/Users/liamwelsh/Claude/vant-hunts/THEOREM.md:90), lines 90–113, for the physical entry convention. Its subsequent finite-support closure argument is not an assumption of D1–D3.
- [Referee4 interval check source](/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4/c_iv.py:15) was inspected to confirm the segment-index/entry-end interpretation; no reference script or simulation was executed.
- Existing [closure report](initial_programme_closure_report.md), [manuscript correspondence](manuscript_lean_correspondence.md), [theorem catalogue](formal_theorem_catalogue.md), [reconciliation issues](reconciliation_issues.md), especially I3/I5/I6/I8, and [release-integrity note](release_integrity_note.md) remain historical records.

| Read-only source | SHA-256 |
|---|---|
| `vant-hunts/MECHANISM.md` | `7c91471e6e0b2bcb9a0f9e2697bdde2bbf5cd9e4e346639ccc294f9845b0ae7c` |
| `vant-hunts/THEOREM.md` | `2ea5f1b421e0ea4f992c4d86cecab90de7caa1fe8f5f19267ba806089b47365d` |
| `referee4_report_2026-10-11.md` | `108cc453e578e690330b3fde145866814c2123d8c05c062f4696616795ac2c13` |
| `referee4_blind_derivation_2026-10-11.md` | `5c55985b1c62daf79366754d40be992275382c39285e950f9afd8db07a300995` |

These hashes identify the readings; they are not modifications of the frozen historical reference manifest. The final D0 verification must preserve all archived programme files and both frozen C2 inventories. No new Lean theorem, source module, dependency, commit or tag is delivered by D0.
