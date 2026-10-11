# Reconciliation issues and manuscript-only proposals

2026-10-11. No Lean defect was found in the reviewed reconstruction, cell-box or physical-surgery proof interfaces. Kernel verification, signature preservation and conceptual correspondence have different meanings; passing the kernel does not establish the missing dynamical interpretation. The priorities below concern statements of scope and manuscript notation. No source or reference patch has been applied.

All suggested wording is **PROPOSAL — NOT APPLIED**. These are review suggestions, not approved changes or new proof obligations undertaken in this closure task. Exact claim references and classifications appear in [manuscript_lean_correspondence.md](/Users/liamwelsh/Claude/turmite-lean/docs/manuscript_lean_correspondence.md).

## I1 — Highest priority: affected counts do not establish the global population claims

**Locations.** [MECHANISM §12gj S1/S2](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17631), lines 17631–17659; [§12gg Theorem 1/2](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17389), lines 17389–17445; [§12gl old/new population reduction](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17762), lines 17762–17788. Correspondence D2–D4, S1c, S2iii-c and S2old-b.

**Finding.** [TurmiteLean.Reconstruction.reconstructionBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/ReconstructionBijection.lean:34) reconstructs precisely new classes meeting F. [TurmiteLean.JoinSplitIdentity.endpoint_identity_int](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/JoinSplitIdentity.lean:98) equates J−splitCount with the old-minus-new count of that subtype. Lean does not define Lost, Born°, Fresh, Γ, attached companions, lap parity, nonblankness or diameter bins. The missing identifications are A_all=#Lost=1+#attached and B_all=#Born°+1 on the applicable lap branch. Binwise population equations need additional eligibility and endpoint-identity bridges. Unaffected preservation alone does not supply them, and arbitrary global lattice component counts may be infinite.

**Minimal boundary example.** For F empty, [TurmiteLean.JoinSplitIdentity.empty_affected_count](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/JoinSplitIdentity.lean:134) gives zero affected classes, and [TurmiteLean.JoinSplitIdentity.empty_events](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/JoinSplitIdentity.lean:142) gives zero events. There is no skeleton class from which to remove an origin curve. This does not contradict the manuscript's explicit M≥1 branch; it shows why that branch cannot be omitted when applying a “count minus one” formula.

**PROPOSAL — NOT APPLIED**

> The A–C2 Lean programme verifies reconstruction and surgery for the finite population of curve classes meeting the fixed exchanged set F, under eventual return. Its identification with Lost before the lap and Born° together with the origin curve afterwards, and the parity/nonblank/bin refinements used in the population ledger, remain manuscript arguments. Apply the origin subtraction only on the stated M≥1 branch after establishing those identifications.

**Disposition.** Documentation limitation; a future dynamics/population bridge would be a separately authorised programme. Do not weaken the proved affected theorem or encode these equalities as new axioms.

## I2 — High priority: the closure premise remains external

**Locations.** [THEOREM Step 2](/Users/liamwelsh/Claude/vant-hunts/THEOREM.md:114), lines 114–127; [MECHANISM §12gj setting](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17613), lines 17613–17629. Correspondence D7/S0b.

**Finding.** [TurmiteLean.SegmentExtraction.finite_affected_implies_termination](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/SegmentExtraction.lean:23) proves the finite-old-affected implication. It does not prove finite rotor support implies finite curves, nor derive that property from LLRR dynamics. [TurmiteLean.GeometricExamples.uniform_not_terminates](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/GeometricExamples.lean:187) is a kernel-accepted nonreturn example in a valid infinite configuration. That example does not satisfy a claimed finite-support premise and is not a disproof of THEOREM Step 2.

**PROPOSAL — NOT APPLIED**

> For the formally verified reconstruction, assume each outgoing half-edge trajectory from F returns to F. Finite old affected half-edge components suffice, as proved in Lean. The finite-rotor-support closure argument of THEOREM Step 2 is used here as an external mathematical premise and has not itself been formalised.

**Disposition.** No circular reconstruction assumption found. The scope statement needs to preserve the distinction between the proved implication and its unformalised dynamical premise.

## I3 — High priority notation: full Q-orbits are counted twice in P4 wording

**Locations.** [MECHANISM §12gm P1](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17851), lines 17851–17864; [P4](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17900), lines 17900–17911; [segment permutation answer](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17945), lines 17945–17949. Correspondence P4d.

**Finding.** P1 correctly gives two Q-orbits per component on the 4M half-edges. P4 calls the Q_D orbits companions/pieces and writes Born°⊔{Γ} as the union of cycles(Q restricted to κ), without specifying an entry restriction or grouping into orbit pairs. Taken literally as full-permutation cycles, the right side double counts. The intended component-level result may be correct; the wording is ambiguous.

**Minimal kernel witness.** [TurmiteLean.AlternatingGraph.shared_edge_two_singletons](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/OrbitCorrespondence.lean:318) has one S/R component and two singleton Q-orbits. [TurmiteLean.AlternatingGraph.componentOrbitPairBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/OrbitCorrespondence.lean:306) proves the general pair convention. Restricting to entries or using the 2M-segment Q̂ would remove the factor two, but those restriction/segment-permutation theorems have not been formalised here.

**PROPOSAL — NOT APPLIED**

> On the full half-edge carrier, the pieces and reconstructed curves correspond to unordered pairs of Q_D-orbits and Q-orbits respectively. In the P4 decomposition, “cycles” means these orbit pairs. Alternatively, explicitly restrict the permutation to entry half-edges, or formulate the statement using Q̂ on the segments, with one orbit per curve.

**Disposition.** Review the notation before citing P4 as a literal permutation-cycle identity. No assertion is made that the corrected hypergraph theorem is false.

## I4 — Medium priority: mixed midpoint and half-edge wording persists

**Locations.** [MECHANISM §12gj heading and §0](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17611), lines 17611–17629; [S1](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17631), lines 17631–17643. The blind derivation uses midpoint ports; §12gk and the corrected referee3 report explicitly supersede that convention.

**Finding.** The heading still says v1 although the body says v2. S1's vertex expression P∪internal midpoints combines corrected half-edge P with old midpoint language. The contracted port graph in Lean is unambiguous: each half-edge has its tagged S and R incidence; an adjacent pair contributes an empty S-edge. Parallel S/R edges remain distinct. This retains curves entirely within F.

**PROPOSAL — NOT APPLIED**

> In the finite port graph, the vertices are the 4M cell-side half-edges P. The edges are the tagged surviving-segment matching S, including empty segments, and the tagged new internal-arc matching R. An expanded midpoint/arc graph may be used separately, but its vertex set and contraction to the port graph should be defined explicitly.

Update version labels only after manuscript review. The original blind derivation's 4M−2e midpoint count must not be substituted into the corrected formalisation.

**Disposition.** Editorial/model-presentation discrepancy. No issue found with Lean's retained empty edges or parallel-edge treatment.

## I5 — Medium priority: integer boxes and bin changes need their exact conventions

**Locations.** [MECHANISM §12gd D1](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17109), lines 17109–17112; [§12gj S1′/S5′](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17645), lines 17645–17647 and 17689–17702; [§12gm P5](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17923), lines 17923–17937; [referee4 §2.5](/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_report_2026-10-11.md:179), lines 179–203. Correspondence D1, S1prime-b/c, S5b and P5.

**Finding.** C1 proves integer extrema of cells carrying internal arcs, including blank cells on the frozen curve. The census diameter adds one to the maximum span. There is no equality theorem with whole tile squares, continuous quarter-circle boxes or historical visits. P5's corrected body includes β(K_j), both flanking interval boxes and both site cells; its header is looser. S5′'s phrase that the bin lies above exactly when added intervals reach beyond box(K) is insufficient if read as any strict box growth. A bin change needs a power-of-two diameter threshold.

**Minimal arithmetic example (paper only).** Integer support cells (0,0),(4,0) have inclusive D=5 and bin 2. Adding (5,0) strictly enlarges the box, but D=6 still has bin 2. This is an example of the invalid box-growth-to-bin-growth inference, not a claimed legal retained-companion counterexample or new Lean theorem. Conversely the points (0,0),(2,0) have D=3/bin 1; adding (3,0) gives D=4/bin 2.

**PROPOSAL — NOT APPLIED**

> Throughout the box reconstruction, box means integer extrema of arc-supporting cell coordinates and D is the inclusive maximum span. The P5 lower bound contains the companion interval, both flanking intervals and both site cells. The reconstructed bin rises only if the resulting inclusive diameter crosses the next power of two; strict enlargement of the cell box alone is insufficient.

**Disposition.** Preserve the corrected threshold body as authoritative. No issue found in the exact C1 hull theorem.

## I6 — Medium priority: full-F intermediate counts and orientation are essential

**Locations.** [MECHANISM §12gm P2/P2′](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17866), lines 17866–17880; [§12gn](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17953), lines 17953–17975; [referee4 §§2.2–2.3](/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_report_2026-10-11.md:82), lines 82–153. Correspondence P2b/P2prime-a.

**Finding.** The corrected manuscript and C2 agree: S is extracted once using the full F, and every intermediate count includes all classes meeting F, even those not yet touched by the switched prefix. A physical cell switch changes both arcs, with the canonical entry/exit exclusion derived from lattice geometry. The discarded abstract ±1 argument is invalid without that exclusion.

**Minimal accepted examples.** [TurmiteLean.LocalSurgery.abstract_neutral_switch](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/LocalSurgery.lean:180) uses S={N,S},{E,W} and either physical R choice; both graphs have one component. It is an abstract counterexample, not a terminated Truchet segment extraction. [TurmiteLean.JoinSplitExamples.two_orders](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/JoinSplitExamples.lean:222) shows valid order-dependent traces 2→3→2 versus 2→1→2, while both totals equal one join and one split.

**PROPOSAL — NOT APPLIED**

> All intermediate counts in the surgery ledger refer to the fixed full F. The ±1 law is a geometric theorem using the entry/exit bipartition; it is not a law of arbitrary simultaneous two-pair matching surgery. Define local events from connectivity before deriving their numerical effect.

**Disposition.** **No issue found** with the corrected manuscript body or the Lean count/sign convention. The proposal merely consolidates the existing repair.

## I7 — Lower priority: origin and names need consistent presentation

**Locations.** [MECHANISM §12gj Born notation](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17701), lines 17701–17702; [S2 origin marker](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17649), lines 17649–17652; [corrected P1 origin selection](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17855), lines 17855–17860; [referee4 origin correction](/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_report_2026-10-11.md:57), lines 57–81; [referee4 notation comment](/Users/liamwelsh/Claude/vant-hunts/results/theory/referee4_report_2026-10-11.md:263), lines 263–267.

**Finding.** §12gj Born excludes the origin and equals §12gg Born°. The letter Q denotes both a permutation and elsewhere a split count. The S2 shorthand “half-edge carrying m₀” requires the later P1 two-case correction: the two half-edges at m₀ if both incident cells are exchanged; otherwise the segment through m₀. Selecting all four half-edges of an origin cell is ambiguous. Lean uses `splitCount` and has no origin-selection API. The §12gm heading also retains a v1 label beside corrected v2 text.

**PROPOSAL — NOT APPLIED**

> Write Born° consistently for the born curves excluding Γ. Reserve Q for the product permutation and use a different symbol for the split count. State the corrected m₀ half-edge/segment selection wherever origin subtraction is introduced, and make the M=0 branch explicit.

**Disposition.** Editorial reconciliation only; no origin theorem is claimed by the initial formal programme.

## I8 — Scope inventory: S3/S5′ and manuscript Milestone 4 are not formally closed

**Locations.** [S3/S4/S5′](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17665), lines 17665–17702; [P1(ii), P2, P3–P5 and Q̂](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17855), lines 17855–17951; [§12gn](/Users/liamwelsh/Claude/vant-hunts/MECHANISM.md:17953), lines 17953–17975. Correspondence S3a–c, S5a, P1ii, P2a, P3, P4, P5 and Qhat.

**Finding.** A–C2 proves structural reconstruction, cell-support hulls and physical sequential surgery. It does not prove the legal-realisation minimality examples S3, the whole-companion-retention statement S5′, single-Q-orbit boxes, commuting τ_x factorisation, the interval-successor permutation, attachment hypergraph restrictions/additivity, planar/Jordan chord statements, the self-surgery q formula or the flanking-bin/2M-segment permutation theorems. Referee proofs and enumerations remain external evidence. In particular, “each cell once” is not “each interval once,” and “two arcs share a cell” is not a formal hypergraph theorem.

**PROPOSAL — NOT APPLIED**

> When listing formal verification coverage, label A–C2 as the finite affected reconstruction, integer cell-box and sequential physical surgery core. Label the origin/dynamics, interval/hypergraph, analytic topology, binwise population and statistical claims as outside that kernel-verified core.

**Disposition.** This audit stops here. Future work should start only with separately authorised scope, not by reinterpreting the current completion statement.

## Audited sections where no issue was found

- **A's two-orbit pairing:** no finiteness hidden in the structural bijection; the shared-edge singleton case is included and tags retain degree two.
- **B1 extraction:** termination is an eventual-return hypothesis rather than a supplied matching or desired conclusion. First-return uniqueness, reversal and distinct endpoints are derived.
- **B2 actual reconstruction:** new curve classes are defined independently; connectivity reflection and port coverage construct the bijection. Unaffected preservation has no termination premise.
- **C1 support/hull:** decomposition is first proved at arc level, then projected to cells. Only a curve's own R-arcs contribute exchanged-cell points. Empty segments use no point box. Separate arcs sharing a cell remain distinct.
- **C2 repaired geometry:** entry/exit orientation is proved, the opposite singleton matching is excluded, finite singleton reachability is derived using intermediate support, and the local ±1 law is proved before telescoping.
- **C2 ledger:** split increases and join decreases the full-F count. The natural equality avoids truncated subtraction; the integer equality has the expected sign. Individual order independence is separately proved from the ledger plus event total.
- **Verification integrity:** 738 named signatures and 1,552 transitive dependency records match the frozen C2 baseline. Only standard Lean foundations occur. No placeholder/custom axiom or source change was found.

These findings are a proof-source and conceptual-boundary review by this audit, not a second independently implemented proof checker, independent reconstruction theorem or verification of the research simulation results.
