# Milestone C2 — join–split identities for actual sequential Truchet surgeries

2026-10-11. **C2-A through C2-E complete and kernel verified.** The complete library verification and transitive dependency audit pass.

## Conventions and preliminary audit

The [specification](milestone_C2_specification.md) was written before C2 implementation, after reading AGENTS.md, the earlier specifications/reports, MECHANISM §12gj v2 and the corrected §12gm/§12gn surgery statements, THEOREM Step 2 and both referee3 documents. The independently rerun C1 baseline passes with 1,198 audited constants, 548 named signatures, 28 checked Lean sources and 27 Lake jobs; see [baseline verification](milestone_C2_baseline_verification.txt). Baseline signatures and kernel dependencies are also retained for comparison.

Ports are corrected cell-side half-edges. One operation switches one physical cell tile, replacing both old arcs by both complementary arcs simultaneously. Parallel segment/local edges remain distinct. An empty surviving segment remains an edge. No midpoint quotient or internal-cycle correction is introduced.

The abstract neutral gap is real: the opposite-side segment matching N/S,E/W together with either physical tile pairing has one connected component. `LocalSurgery.abstract_neutral_switch` verifies both counts. This is an abstract matching example, not a geometric Truchet example. The current manuscript explicitly repairs its earlier unrestricted ±1 argument using checkerboard entry/exit orientation. The delivered proof follows that correction; it finds no conflict or new hypothesis requiring a changed theorem.

## Definitions, assumptions and verified construction

The main inputs remain exactly `T : Configuration`, `F : ExchangedCells` and `h : SegmentExtraction.Terminates T F`. F carries a finite distinct cell list. Termination asserts eventual return of the old trajectories from the full F. It does not assume a component-count change, finite support of every curve or the endpoint identity.

`SequentialRepairing.Order F` is any distinct list with membership exactly F. `stage T order k` switches the first k cells of that list. `stage_zero`, `stage_final`, `stage_step`, `stage_agrees`, `next_not_switched` and `each_cell_once` prove the initial/final configurations, the actual single-cell switch at each step, agreement outside F and exactly one occurrence of every F-cell. Empty and disconnected F are permitted.

`localMatching U F` is the fixed-point-free involution supplied by the actual current tiles, including the old pairings at cells not yet switched. `fixedSkeleton T F h U` pairs that matching with S extracted from the original T,F,h. `initial_local_matching` and `final_local_matching` identify its endpoint pairings.

`firstReturn_transport`, `termination_transport` and `segment_matching_transport` prove extraction invariance under changes confined to F. For a current U agreeing with T outside F, unswitch U on all of F. Its extracted matching is still S, its repaired pairing is U's current pairing, and switching back gives U. This proves the reduction to B2 rather than assuming an intermediate reconstruction theorem:

```lean
TurmiteLean.SequentialRepairing.intermediateBijection
  (T U : Configuration) (F : ExchangedCells)
  (h : SegmentExtraction.Terminates T F)
  (agree : SequentialRepairing.AgreeOutside T U F) :
  Bijection (SequentialRepairing.fixedSkeleton T F h U).Component
    (F.AffectedComponents U)

TurmiteLean.SequentialRepairing.intermediate_port_connectivity
  (T U : Configuration) (F : ExchangedCells)
  (h : SegmentExtraction.Terminates T F)
  (agree : SequentialRepairing.AgreeOutside T U F) (p q : F.Port) :
  (SequentialRepairing.fixedSkeleton T F h U).Connected p q ↔
    U.CurveConnected (F.global p) (F.global q)
```

`stageBijection` specialises this to every stage. `stage_skeleton_count` supplies a `HasCardinality` certificate for its quotient. `affected_finite` proves that the finite port list covers the actual affected classes; `ComponentCardinality.affectedCount` chooses their unique certified natural cardinality. This counts **all curve classes meeting the full F** at every stage, including before any cell is switched. It does not count only the switched prefix or all curves in the infinite tiling.

C1 is used for one specific purpose: `intermediate_support_finite` applies its finite affected-support result through the verified unswitch bridge. `TruchetOrientation.component_finite` expands the finite cell support into four half-edges per cell. B1 then proves `singleton_termination` for a next cell x∈F, allowing actual singleton segment extraction at that stage. Unaffected curves need not be finite.

## Local surgery and exact connectivity patterns

`TruchetOrientation.isEntry` makes vertical sides entries at even cells and horizontal sides entries at odd cells. `cross_entry` and `internal_entry` prove that external crossings and physical internal arcs reverse this Boolean. `power_entry` proves that the two-step product preserves it; `segment_entry` proves that an extracted surviving segment reverses it. Opposite sides of a cell have the same entry status. Therefore `sideMatching_noncrossing` excludes the opposite-side matching. The exhaustive four-side theorem `matching_is_tile` proves that the residual singleton matching is one of the two physical tile matchings.

`LocalSurgery.Split U x` is defined by actual connectivity of N and S at x. `Join U x` is its negation. These definitions do not refer to numerical component changes. `opposite_criteria_equivalent` proves the equivalent E/W criterion. `entry_sides` and `split_iff_entry_sides_connected` identify exactly the two manuscript entry sides. The side labels work equally when N/S are the exits.

`four_port_patterns` gives the complete old four-port classification under singleton termination:

```lean
U.CurveConnected ⟨x,p⟩ ⟨x,q⟩ ↔
  LocalSurgery.Split U x ∨
    LocalSurgery.tileLabel (U x) p = LocalSurgery.tileLabel (U x) q
```

In a split, all four sides lie on one old curve. In a join, exactly the two current tile pairs are the two old curve classes. This keeps the two distinct arcs of a tile separate. The finite side graph has two components if its segment matching equals the current tile, and one otherwise. `singleton_surgery` derives exactly 2→1 for a join and 1→2 for a split. It also proves that switching preserves the residual singleton S.

To transfer this to the required full-F population, `AffectedPartition.partition` gives a bijection from F-affected classes to the disjoint sum of x-affected classes and F-affected classes avoiding x. `remainingBijection` restricts B2's unaffected-component bijection and proves preservation of their F-hit property by actual paths. `count_partition` proves cardinality additivity; `remaining_count_preserved` proves that the other contribution does not change. Thus:

```lean
TurmiteLean.AffectedPartition.local_surgery
  (T U : Configuration) (F : ExchangedCells)
  (h : SegmentExtraction.Terminates T F)
  (agree : SequentialRepairing.AgreeOutside T U F)
  (x : Cell) (hit : F.Contains x) :
  (LocalSurgery.Split U x ∧
    ComponentCardinality.affectedCount (SequentialRepairing.toggle U x) F =
      ComponentCardinality.affectedCount U F + 1) ∨
  (LocalSurgery.Join U x ∧
    ComponentCardinality.affectedCount (SequentialRepairing.toggle U x) F + 1 =
      ComponentCardinality.affectedCount U F)
```

`split_iff_count_increases` and `join_iff_count_decreases` establish necessity and sufficiency of these independent topological criteria. `no_neutral` proves unequal full-F counts. There is no neutral event count in the Truchet ledger because the exclusion is proved. The abstract neutral example remains separately available as the warning against dropping the geometry.

## Ledger, endpoints and order independence

`splitAt`/`joinAt` apply the connectivity criteria to the actual current configuration and the next cell. `splitCountAt`/`joinCountAt` count those events recursively; the final `splitCount`/`joinCount` evaluate at the order length. Neither count contains the endpoint identity in its definition. `event_cases` proves an exclusive exhaustive classification at valid indices. `prefix_identity` derives the natural-number ledger by induction from `stage_local_surgery`. The endpoint statements are:

```lean
TurmiteLean.JoinSplitIdentity.endpoint_identity_nat
  (T : Configuration) (F : ExchangedCells)
  (h : SegmentExtraction.Terminates T F)
  (order : SequentialRepairing.Order F) :
  JoinSplitIdentity.finalCount T F + JoinSplitIdentity.joinCount T order =
    JoinSplitIdentity.initialCount T F + JoinSplitIdentity.splitCount T order

TurmiteLean.JoinSplitIdentity.endpoint_identity_int
  (T : Configuration) (F : ExchangedCells)
  (h : SegmentExtraction.Terminates T F)
  (order : SequentialRepairing.Order F) :
  (JoinSplitIdentity.joinCount T order : Int) -
    (JoinSplitIdentity.splitCount T order : Int) =
  (JoinSplitIdentity.initialCount T F : Int) -
    (JoinSplitIdentity.finalCount T F : Int)
```

A is the actual old full-F affected count, B the actual new full-F affected count; joins decrease and splits increase it. Natural subtraction is avoided. The split count is never named `Q` in Lean; `AlternatingGraph.Q` retains its established S∘R meaning.

`endpoint_counts_order_independent` proves equal initial and final stage counts for any two `Order F` values. `difference_order_independent T F h a b` proves equality of their integer join-minus-split values. The stronger result is independently justified: `prefix_event_total` and `event_total` prove J+splitCount equals the number of switched cells; `order_length` proves this is |F| for every enumeration. Combining that equation with the endpoint ledger yields:

```lean
TurmiteLean.JoinSplitIdentity.individual_counts_order_independent
  (T : Configuration) (F : ExchangedCells)
  (h : SegmentExtraction.Terminates T F)
  (a b : SequentialRepairing.Order F) :
  JoinSplitIdentity.joinCount T a = JoinSplitIdentity.joinCount T b ∧
    JoinSplitIdentity.splitCount T a = JoinSplitIdentity.splitCount T b
```

Thus the corrected manuscript's stronger total-count assertion holds, although the event assigned to a particular cell can change with the order.

## Kernel-checked geometric examples

`SurgeryComputation` evaluates the actual blank-tiling first-return endpoint, followed by the actual current local tile pairing. Its period and two-orbit classification obligations are checked with trusted `decide`. The period bound 12 is a common multiple, not an assertion of minimal period. `configuration_count` uses the proved classification to construct a quotient bijection, then the intermediate geometric bridge gives the actual full-F curve count. Tables do not define these counts or supply a desired count-change assumption.

Each `*_stage_k` theorem proves an exact affected count; `*_trace` combines every stage, and `*_events` verifies the event totals. The orders shown use the existing cell list unless indicated otherwise.

| Genuine geometric case | Full-F stage counts | Events | Joins / splits |
|---|---|---|---|
| Empty F, arbitrary old T | [0] | none | 0 / 0 |
| Single (0,0), blank | [2,1] | join | 1 / 0 |
| Adjacent (0,0),(1,0), blank | [3,2,1] | join, join | 2 / 0 |
| Separated (0,0),(4,0), blank | [4,3,2] | join, join | 2 / 0 |
| Disconnected clusters (0,0),(1,0),(4,0),(8,0), blank | [7,6,5,4,3] | four joins | 4 / 0 |
| Shared S/R case, old sharedOld, F single | [1,2] | split | 0 / 1 |
| Old sharedOld, F adjacent, origin first | [2,3,2] | split, join | 1 / 1 |
| Same old tiling and F, neighbour first | [2,1,2] | join, split | 1 / 1 |

`adjacent_stages_retain_empty_segment` explicitly retains the adjacent E/W empty S-edge at every stage. Existing B1/B2 shared-edge declarations remain intact. `two_orders` verifies the two different traces and equal totals; the four `adjacent_shared_*_0/1` event declarations prove their individual topology classifications. `empty_counts_and_events` proves zero initial count, final count and event counts with no artificial origin class.

## Modules and dependencies

Eight new modules provide the construction, cardinality helpers, orientation, singleton surgery, affected-population partition, ledger, computation bridge and examples. Root imports and the verification module list include all eight. Earlier A/B1/B2/C1 mathematical sources, definitions, statement names and verification coverage are preserved. README describes C2 and links its specification and report.

```mermaid
flowchart TD
  Inputs["Old T, finite F, B1 termination"] --> Seq["Distinct order → actual sequential cell switches"]
  Inputs --> S["B1 actual surviving segment matching S"]
  S --> Transport["Proved extraction invariance outside F"]
  Seq --> Current["Current old/new physical local pairings"]
  Transport --> Bridge["Unswitch reduction → B2 intermediate bijection"]
  Current --> Bridge
  B2["B2 reconstruction and unaffected preservation"] --> Bridge
  Bridge --> Support["C1 finite affected support → finite half-edge trace"]
  Support --> Singleton["B1 singleton extraction at next cell"]
  Geometry["Checkerboard crossing/internal-arc orientation"] --> Exclusion["Singleton S reverses entry/exit → no third matching"]
  Singleton --> Exclusion
  Exclusion --> Local["A finite connectivity classification: join 2→1 / split 1→2"]
  A["A two-orbit theorem; certified finite cardinality"] --> Local
  B2 --> Preserve["Full-F affected curves avoiding x preserved"]
  Preserve --> Delta["Disjoint population partition → exact full-F ±1"]
  Local --> Delta
  Delta --> Ledger["Prefix induction → B+J=A+splitCount"]
  Bridge --> Endpoints["Actual common endpoint populations"]
  Ledger --> Difference["Integer identity and order-independent difference"]
  Endpoints --> Difference
  Ledger --> Strong["Independent J+splitCount=|F| → individual totals invariant"]
```

## Verification evidence and boundary

The full `sh scripts/verify.sh` passes with Lean 4.34.1 / Lake 5.0.0-src+5045d00 and only Lean/Std. It builds the complete library, directly compiles all old and new theorem modules, regenerates every named signature, audits every project constant transitively, scans proof sources for prohibited constructs and checks preservation against the baseline. The final evidence covers **1,552 audited declarations, 738 named signatures, 36 Lean source files and a successful 35-job Lake build**. All 548 baseline named signatures and all 1,198 baseline kernel dependency records are preserved exactly. Each substantial new module was compiled and built during development; the final full verification includes them all.

Inspect [complete theorem signatures](theorem_statements.txt), [transitive kernel dependencies](kernel_axiom_audit.txt), and [verification log](verification_log.txt). The key theorem dependencies are only Lean's standard foundational `propext`, `Classical.choice` and `Quot.sound`; these are not new manuscript hypotheses. No dependencies were added. Reference trees were only read; all writes, builds and generated evidence stayed inside turmite-lean.

The verified conclusion is the finite full-F join–split identity for actual frozen Truchet surgeries. No origin/Born° adjustment or LLRR Lost/Born identification is proved here. Interval factorisation, dynamics, scaling, finite rotor-support closure and analytic continuous-curve embeddings remain outside scope. No C2 proof obligation is left incomplete; the abstract neutral example explains exactly why the unrestricted matching version would need a different statement.
