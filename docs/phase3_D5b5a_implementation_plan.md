# D5b.5a — Proposed geometric implementation plan

2026-10-15. **Plan only.** The accompanying
[mathematical specification](phase3_D5b5a_geometric_specification.md) contains
the definitions, both support inclusions, exact-box proof, conditional bin
criteria and adversarial controls. D5b.4c-b R1–R4 is approved and immutable.
No D5b.5b Lean implementation, import or verifier change is authorised now.

## 1. Recommendation and review decisions

Use four sequential implementation gates, S1–S4, each with an independent
kernel/preservation audit before the next starts. The recommended minimum is
cell-support reconstruction, exact integer boxes, local flanking containment,
then generic inclusive-dimension/threshold predicates. Do not make old-owner
or intermediate-piece geometric reconstruction, full physical arc-set equality,
a logarithm function or topology prerequisites for these core gates.

Review the following concrete choices before authorising D5b.5b:

1. Adopt the half-open departure convention: r=1 contributes I; r=2 contributes
   I and fI, with each interval's raw support plus its actual new local end-cell
   coordinate. The terminal ΨI is a routing endpoint, not another departure.
2. Keep compressed support defined from native Ψ-class membership and these
   traces, before either the full-class or physical-curve bridge is invoked.
3. Prove the identity-on-intervals conversion between separately defined
   `CurrentIntervalOrbitClass ... V` and D3 `IntervalOrbitClass`, and prove
   physical reconstruction coherence. Do not manufacture a coercion.
4. Use `supportBox` of independently finite compressed support as the public
   BΨ, with an equal finite-hull presentation. The reverse choice is equally
   valid if its exactness is proved first.
5. Make the primary comparator an explicit optional integer box. Use β⁺ for a
   naturally proved lower comparator; require retention/containment when naming
   an old Γ, old companion or intermediate piece box.
6. Start with `InScaleBin` and promotion predicates. Empty boxes have no bin.
   Dyadic thresholds are 2^k on **inclusive** diameter. No total logarithm API
   is necessary.

No open mathematical obstruction was found to this minimum. There are new
finite proof-engineering obligations; their absence from the existing library
is not a licence to assume them. All new declarations should remain under
`TurmiteLean.Phase3`, including general full-final conversion and box arithmetic,
to preserve frozen declaration families.

## 2. Shared frame, interfaces and dependency order

The specification's W is exactly T,F,h,γ,star. Write ℐ for the accepted fixed
S-edge interval carrier, G for Γ-owned labels, V for the full switch, f for its
actual successor, OΨ for the independently defined Ψ quotient and Φ for the
accepted inclusion bijection into full final native classes. Weaker interfaces
omit γ/STAR explicitly where possible.

Proposed files; **none is created during D5b.5a**:

| Gate | New production module | Explicit imports / responsibility |
|---|---|---|
| S1 | `TurmiteLean/Phase3/GammaReturnSupport.lean` | Accepted `GammaReturnOrbits`, `Phase2.IntervalSupportReconstruction`; typed return indices/traces, independent support, finite enumeration, final-native/D3 conversion and physical support coherence |
| S2 | `TurmiteLean/Phase3/GammaReturnBoundingBox.lean` | New S1, accepted `Phase2.IntervalBoundingBox`; independent supportBox/finite hull, exactness and full/physical box equality |
| S3 | `TurmiteLean/Phase3/GammaFlankingBounds.lean` | New S2, accepted `LocalIncidence`; local support/box bounds, weaker unmarked full-final statements and marked companion interpretation |
| S4 | `TurmiteLean/Phase3/GammaGrowthBins.lean` | New S2/S3, accepted `BoundingBox`; inclusive dimensions, threshold predicates, valid implications with explicit comparators |
| Each gate | Corresponding `GammaReturnSupportExamples`, `GammaReturnBoxExamples`, `GammaFlankingExamples`, `GammaGrowthBinExamples` | Accepted physical frames plus preceding new theorem modules; keep core proofs independent of example computations |

The production S1/S2 proofs need neither `GammaSlots` nor
`GammaReturnFactorisation`: geometry follows the independently constructed
physical return, not the algebraic factorisation. Example modules may import
accepted factorisation examples when testing rejected direction/order choices.
Do not put an example dependency into the core support definitions.

```mermaid
flowchart TD
  R[Accepted physical return and independent native quotient] --> S1[S1: return-step support]
  C[Accepted successor-final equality and D3 geometry] --> K[S1: identity quotient conversion and coherence]
  S1 --> E[S1: both support inclusions]
  K --> E
  E --> S2[S2: exact independent boxes]
  H[Accepted finite hull calculus] --> S2
  L[Accepted actual old flanks and final routing] --> S3[S3: local containment]
  S2 --> S3
  S3 --> S4[S4: explicit comparator and threshold tests]
  S2 --> S4
  X[Physical controls and negative claims] --> S4
```

Definitions flow from interval geometry to compressed support and boxes. The
arrows to physical equality are proofs only. There is no reverse definition
from reconstructed curves, attachment components or desired bin counts.

## 3. S1 — Typed return support and exact full-orbit correspondence

### Definitions and exact proposed interfaces

The following are review interfaces, with all notation from the specification.
They are not newly compiled Lean declarations.

```text
GammaReturnStepIndex (I:G) := Fin (gammaReturnTime ... I)
returnStepInterval (I:G) (k:GammaReturnStepIndex I) : ℐ := f^k.val(I.val)
returnStepSite I k : Cell := ε(returnStepInterval I k)
returnStepArc I k : V.Arc := V.arc (F.global (e(returnStepInterval I k)).val)

ReturnSegmentSupport I c := ∃k, A(returnStepInterval I k,c)
ReturnExchangedSupport I c := ∃k, returnStepSite I k=c
ReturnStepSupport I c := ReturnSegmentSupport I c ∨ ReturnExchangedSupport I c
GammaReturnSupport (O:OΨ) (c:Cell) :=
  ∃I:G, gammaReturnClass ... I=O ∧ ReturnStepSupport I c

FullNativeSupport (H:Of) (c:Cell) :=
  ∃J:ℐ, [J]_f=H ∧ (A(J,c) ∨ ε(J)=c)
```

Derive routing-record membership/terminal proofs from accepted R2. Do not
accept a route/geometry/correspondence field whose conclusion is unproved.
Construct a covering Γ list by filtering existing `intervalLabels`; repetitions
are allowed. Prove finite raw-plus-point unions before physical reconstruction.

Principal interfaces, quantified over W unless explicitly weaker:

```text
gamma_return_step_cases (I:G) : the actual one/two departure lists and terminal identity
gamma_return_step_arc_cells (I:G) (c:Cell) : projected V-arc support ↔ ReturnStepSupport I c
gamma_return_step_label_class (I:G) (k:Fin(r I)) : [label I k]_f=[I.val]_f
  -- numerical trace theorem: T,F,h,γ suffice; STAR is unnecessary

gamma_return_support_representative (I I':G) :
  GammaReturnOrbit ... I I' → ∀c, Support([I]) c ↔ Support([I']) c
gamma_return_departures_cover (O:OΨ) (J:ℐ) :
  [J]_f=Φ O → ∃I:G, [I]Ψ=O ∧ ∃k:Fin(r I), label I k=J
gamma_return_support_iff_full (O:OΨ) (c:Cell) :
  GammaReturnSupport O c ↔ FullNativeSupport (Φ O) c
gamma_return_support_finite (O:OΨ) : FiniteSupport (GammaReturnSupport O)
gamma_return_exchanged_support_nonempty (O:OΨ) : ∃c, GammaReturnExchangedSupport O c

finalNativeIntervalBijection (T F h) : Bijection Of (Phase2.IntervalOrbitClass T F h)
final_native_support_iff_D3 (T F h) (H:Of) (c:Cell) :
  FullNativeSupport H c ↔ Phase2.OrbitSupport T F h (κ.toFun H) c
final_native_reconstruction_coherent (T F h) (H:Of) :
  D3 reconstruct (κ.toFun H) = current reconstruct H

gamma_return_support_reconstruction (O:OΨ) (c:Cell) :
  GammaReturnSupport O c ↔ V.CurveSupport (reconstructΨ O).val c
```

### Proof sequence and physical checks

1. Establish typed one/two-step descriptions and the raw/local arc-to-cell
   projection. A single interval's raw support excludes F; local arcs use V,
   not T's removed arcs. Raw projection uses `arcCell_arc`, not injectivity of
   cell coordinates.
2. Prove native representative independence directly, then a finite support
   enumeration. Use accepted `interval_support_finite`; take k=0 for nonempty
   local support. No physical box appears in these definitions or proofs.
3. Prove each departure stays in its full native class. For reverse coverage,
   Γ labels use k=0; non-Γ J uses the actual Γ predecessor f⁻¹J and k=1 of a
   two-step return. Invoke accepted inverse/neighbour laws and injectivity of Φ.
4. Prove the quotient conversion κ by current-final successor equality, power
   induction, both relation implications, identity lifts and inverse laws.
   Transfer full support to D3, then prove physical coherence on representatives.
5. Apply accepted D3 support reconstruction once. Do not duplicate C1's global
   geometric reconstruction or obtain support by transporting a physical set.

Controls: all six accepted R4 frames and both return-time branches; blank
singleton fixed Ψ with two departures; shared singleton time-one fixed points;
adjacent zero-arc label; C1's two separate Γ orbits in one piece component;
three-site and two-piece exact return tables. Include a negative check that
Γ-only raw decoration misses the blank singleton's negative extrema. The
accepted square all-empty raw support test exercises boundary-cell necessity;
if promoted to a marked STAR test, prove the marking/STAR instance first.

Difficulty: low/moderate mathematics, moderate formalisation. The main obstacles
are two separately defined quotient types, dependent `Fin r` indices, proof
irrelevance when wrapping Γ labels, and exact raw-arc projection. A small
explicit quotient bridge is sufficient; no new generic return-map library or
Mathlib is justified.

**S1 gate/stop:** independent definitions, both inclusions, finite support,
quotient conversion/coherence, representative independence and physical controls
must pass the full audit before S2. Stop on a needed stronger termination/STAR
hypothesis, an uncovered companion departure, wrong cell convention, a foreign
final-orbit contribution or a physical-pullback definition.

## 4. S2 — Independent Ψ boxes and physical-box equality

Proposed interfaces use W, O:OΨ, optional integer boxes and accepted Exact/Below:

```text
returnStepBox (I:G) := unionList (returnLabels I |>.map (fun J => hull (β J) (point ε(J))))
gammaReturnBox (O:OΨ) := supportBox (GammaReturnSupport O) (S1 finite proof)
fullFinalBox (T F h) (H:Of) := Phase2.orbitBox T F h (κ.toFun H)

gamma_return_step_box_exact (I:G) : Exact (ReturnStepSupport I) (returnStepBox I)
gamma_return_box_exact (O:OΨ) : Exact (GammaReturnSupport O) (gammaReturnBox O)
gamma_return_box_on_exact (O:OΨ) (xs:List G) (cover:∀I,I∈xs) :
  Exact (GammaReturnSupport O) (filtered finite hull on xs)
gamma_return_box_enumeration (O:OΨ) (xs ys:List G)
  (hx:∀I,I∈xs) (hy:∀I,I∈ys) : hull_on xs O = hull_on ys O
gamma_return_box_representative (I I':G) (same:I∼ΨI') : box([I])=box([I'])
gamma_return_box_nonempty (O:OΨ) : gammaReturnBox O ≠ none
gamma_return_box_full (O:OΨ) : gammaReturnBox O = fullFinalBox (Φ O)
gamma_return_box_physical (O:OΨ) :
  gammaReturnBox O = BoundingBoxReconstruction.curveBox T F h (reconstructΨ O)
gamma_return_box_two_endpoints (O:OΨ) :
  end-only expanded-orbit hull = hull using β(J), point σ(J), point ε(J)
```

Proof: `exact_family` plus raw `interval_box_exact` and exact singleton points
proves step and orbit hull exactness. Exact uniqueness gives supportBox,
enumeration and repeat/order independence. S1 support correspondence and
coherence plus D3 `orbit_box_curveBox` give both comparison equalities. For
nonemptiness, use an actual local support witness, not a dummy point. The
start-coordinate conversion uses σ(J)=ε(f⁻¹J) and full-orbit coverage; do not
assert that segment matching S preserves cell coordinates.

Controls: derive new BΨ equalities for all six frames through S1/S2 and accepted
or newly certified physical boxes. The accepted blank/adjacent/shared exact
boxes already have kernel certificates. C1, three-site and two-piece new
extrema are currently finite calculations: certify their actual traces using
accepted `BoundingBoxExamples.actualCells_exact`/`actual_box` or equivalent
finite witness proofs before labelling those new equalities kernel verified.
No Python-only expected-box input can stand in for that proof.

Difficulty: low mathematics, moderate dependent typing/exactness work. Risk:
accidentally giving none an origin point, conflating Exact with filled support,
or defining the compressed box as the physical box. The public type remains
OptionalBox; continuous quarter-arc extents are outside the theorem.

**S2 gate/stop:** exact independent box, all comparison equalities, enumeration
and representative independence, both endpoint conventions and physical checks
must pass. Stop on geometric-cell mismatch or an unproved coherence/finite-box
assumption. No old/intermediate component box is introduced implicitly.

## 5. S3 — Flanking containment and physical controls

Use the independently defined old physical L(J),R(J), with the exact three-label
routing already kernel verified. The production lower bound uses only raw
supports and the two actual site coordinates, not whole old boxes:

```text
flankingSupport J c := A(LJ,c) ∨ A(J,c) ∨ A(RJ,c) ∨ c=σ(J) ∨ c=ε(J)
flankingBox J := hull of β(LJ), β(J), β(RJ), point σ(J), point ε(J)

left_flank_end_cell (T F h) (J:ℐ) : ε(LJ)=σ(J)
full_final_flanking_support (T F h) (H:Of) (J:ℐ) (member:[J]_f=H) :
  ∀c, flankingSupport J c → FullNativeSupport H c
full_final_flanking_box (T F h) (H:Of) (J:ℐ) (member:[J]_f=H) :
  BoundingBox.Below (flankingBox J) (fullFinalBox H)
gamma_return_flanking_support (O:OΨ) (J:ℐ) (member:[J]_f=Φ O) :
  ∀c, flankingSupport J c → GammaReturnSupport O c
gamma_return_flanking_box (O:OΨ) (J:ℐ) (member:[J]_f=Φ O) :
  BoundingBox.Below (flankingBox J) (gammaReturnBox O)
```

The first full-final interfaces have **no γ/STAR premise**. Their proof uses
f(LJ)=J, f(J)=RJ, accepted local inverse/cell laws and full support exactness.
The compressed versions use W and S1/S2. To call L,R Γ flanks add oldOwner(J)≠γ
and use STAR's derived Γ ownership. Do not strengthen the unmarked theorem.

Controls: kernel routing of two-piece J=I₅ with L=I₃,R=I₁ on distinct pieces
but the same final curve; empty companion segment I₅; its distinct attachment
sites (0,1),(0,2). Certify β⁺=[−2,0]×[−1,2] and full B=[−2,2]×[−1,3] as new
kernel geometry before using the future D=4 versus 5 control. Also test the
blank unary case L=R and both site coordinates equal; shared cells must not
collapse arcs/classes. In C1 verify the lower bound orbit by orbit, rather than
substitute the box of its one attachment component.

Difficulty: low mathematics, moderate physical endpoint conversions and finite
example certificates. No planar theorem is involved.

**S3 gate/stop:** weaker full theorem, compressed containment, exact site cells
and the two-piece distinct-piece control must pass. Stop if the argument needs
same-piece opposite flanks, every old K interval, strict enlargement or a
component-to-curve injection. Those are false/unreviewed strengthenings.

## 6. S4 — Explicit growth and bin predicates

Put generic box functions in new Phase3 families, leaving archived BoundingBox
unchanged. Inclusive width/height use `Int.toNat (upper-lower+1)` on some B;
none has numeric dimensions zero but no scale bin. Define

```text
StrictBoxGrowth B0 B := BoundingBox.Below B0 B ∧ B0 ≠ B
InScaleBin (t:Nat→Nat) (k:Nat) (b:OptionalBox) :=
  b≠none ∧ t k≤inclusiveDiameter b ∧ inclusiveDiameter b<t(k+1)
BinPromotion t B0 B := ∃k l, InScaleBin t k B0 ∧ InScaleBin t l B ∧ k<l
```

Primary theorem interfaces, on boxes only (no hidden Truchet/STAR inputs):

```text
inclusive_dimensions_positive (B:BoundingBox) : 0<width(some B) ∧ 0<height(some B)
inclusive_diameter_monotone (B0 B) (below:Below B0 B) : D(B0)≤D(B)
scale_bin_exists_unique (t) (t0:t 0=1) (inc:∀i j,i<j → t i<t j)
  (unbounded:∀n,∃k,n<t k) (b) (nonempty:b≠none) : ∃!k, InScaleBin t k b
bin_equal_iff_threshold (t,k,B0,B) (nonempty:B0≠none)
  (below:Below B0 B) (base:InScaleBin t k B0) :
  InScaleBin t k B ↔ D(B)<t(k+1)
bin_promoted_iff_threshold (t,t0,inc,unbounded,k,B0,B,nonempty,below,base) :
  BinPromotion t B0 B ↔ t(k+1)≤D(B)
bin_promotion_implies_strict_growth (same threshold/comparator frame) :
  BinPromotion t B0 B → StrictBoxGrowth B0 B
```

Existence/uniqueness needs the stated threshold conditions; the same-bin
membership iff only needs the displayed base-bin and containment premises.
Strict increase on Nat already implies unboundedness; either prove that once
or retain the explicit threshold contract. Dyadic instantiation discharges
all these conditions, without a new dynamical assumption or logarithm library.
Derived GEO3 corollaries instantiate B0=flankingBox J and B=gammaReturnBox O
with the proved containment. The comparator must stay visible in the result.
One-bin promotion additionally needs `D(B)<2^(k+2)`.

Incidence definitions reuse actual typed sites and full-orbit membership;
never use box overlap as attachment. Optional material `OldOwnerSupport` and
piece support can be finite unions of fixed intervals and endpoint cells.
If required, their retention lemmas take exactly the predicates in specification
§8.1. **Do not label these actual old/intermediate boxes until the separate
physical support bridge is proved.** A general arbitrary-current geometry API
is not part of the recommended minimum. Direct finite old-curve certificates
suffice for the counterexamples below.

Required positive/negative controls:

- D5a C3: wholly retained old companion K and added supporting cells, but equal
  old/final box [−2,1]². New physical certificate required; currently finite
  calculation. Its four first returns and old/final periods are explicit.
- Blank singleton: whole retention, old D=2 and final D=3, same dyadic bin 1.
  Accepted final box and blank-period facts can be reused, with newly proved
  old-box/diameter/bin statements.
- C1: old K box strictly enlarged only in its shorter axis, D remains 4;
  another C1 output fails to contain old Γ/piece. Do not assert whole K retention.
- Two-piece β⁺ versus final box: strict containment and diameter increase 4→5
  with equal bin 2. Combine S3's new exact boxes with S4 arithmetic.
- Static finite boxes: support added inside a box; point boxes at (0,0),(7,0)
  refute taking the maximum of constituent bins; a dyadic exact-threshold case
  3→4 promotes bin 1→2, and empty boxes remain unbinned.

The S4 development certifies true implications and counterexamples to the
false converses. It does not attempt to prove attachment⇒strict growth,
strict growth⇒promotion or any universal one-octave/typical-growth law.

Difficulty: elementary mathematics, moderate Nat/Int conversion, unique-bin and
physical-example formalisation. No real analysis, topology or Mathlib need was
identified. If kernel-certifying C3 requires a longer finite physical extraction
than expected, retain its current evidence label and report that obligation;
do not weaken its test or claim completion of the required S4 control silently.

**S4 gate/stop:** exact conventions, comparator visibility, valid conditional
implications, all physical/arithmetic counterexamples and final audit must pass.
Stop on a false target, missing physical certificate, off-by-one threshold,
empty-bin artefact or stronger unreviewed hypothesis. Then stop for external
review; no planar/dynamical/asymptotic milestone is implied.

## 7. Future verification and preservation architecture

A later implementation authorisation must explicitly allow a **new** versioned
verifier, e.g. `scripts/phase3/verify_D5b5.py`, append-only aggregate imports and
a minimal current-wrapper selection update. None is changed now. The accepted
`verify_D5b4c.py` has a strict module whitelist and is preserved unchanged.
Every new gate gets a fresh output directory, plus a distinct final audit;
never run a historical evidence-writing wrapper.

Before S1 freeze the actual accepted manifest, including these two approved
D5b.5a documents. On the current unchanged baseline this is 2,567+2=**2,569**
non-ignored files. Reconcile hashes and any authorised later changes before
using that number; do not derive preservation from an untracked-file count.
At each future gate:

1. Compile each new module/example, the aggregate and root project under Lean
   4.34.1. Respect the S1/S2 definition independence in actual imports and code.
2. Record exact new named theorem/declaration types, generated-constant types
   and transitive kernel dependencies. Permit only propext, Classical.choice,
   Quot.sound; scan all nested sources/probes for unproved assumptions/escapes.
3. Compare every accepted record individually: 978 Phase III names, 665 theorem
   types, 1,282 Phase III kernel records, all 3,396 combined records and the
   exact 2,114 non-Phase-III projection. Preserve the original 738 signatures
   and 1,552 records, all 871 archive blobs, prior gate records and all accepted
   source/report/evidence hashes. New constants must belong to new Phase3
   families, including lazily generated auxiliaries.
4. Run the separate archived 59-command read-only audit into a fresh destination.
   Preserve all former logs and output manifests; compare gate snapshots.
5. Check branch/HEAD/index, both annotated tag objects and targets, tracked and
   staged diffs and protected-reference hashes. Reconcile the exact whitelist
   of permitted new files and aggregate/wrapper diffs; never stage for a check.
6. Run addition-equivalent whitespace checks with empty diagnostics. Record
   every physical premise/certificate, separately from Python calculations.
7. Reject circular geometry, expected-box/count assumptions, class/coordinate
   conflation, stronger h/STAR, or silently uncertified required controls.

## 8. D5b.5a read-only audit and current Git state

The immutable D5b.4c-b manifest and completion record were checked before
mathematical work. All 2,567 accepted files matched their accepted hashes,
including earlier gate/output manifests, reports, verifier, aggregate and both
D5b.4c-a documents. The accepted final summary reports exactly
**978 names / 665 theorems / 1,282 Phase III records / 3,396 combined records**.
All pre-existing work is retained; the current task modifies none of it.

Fresh ignored audit destinations are:

```text
.lake/phase3_D5b4c_b/D5b5a_20261015T184815Z_before
.lake/phase3_D5b4c_b/D5b5a_20261015T184815Z_after
```

The existing verifier restricts output destinations to its own approved ignored
root, so those fresh locations are used without editing it. Each invocation is
of current `scripts/phase3/verify_D5b4c.py --gate R4 --out <fresh path> --prior
docs/phase3_D5b4c_b_evidence/final`. It performs 32 main commands and a separate
59-command archive audit, including full builds, individual compiles, exact
named/generated type inventories, recursive scans and transitive kernel audits.
Baseline-only verification does not add a geometric kernel proof.

The pre-drafting and post-drafting audits both passed, with every command
exiting zero. The final preservation record is identified below. Audit manifests, calculations,
command outputs and document hashes remain in ignored project directories:
`.lake/phase3_D5b5a/20261015T184815Z/` and the two verifier destinations above.

| Git/reference item | Preserved value |
|---|---|
| Branch | `phase3-D5-attachments-spec` |
| HEAD | `e6121550c13ce1729e5210407831416f4d57f4ba` |
| Index SHA-256 | `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4` |
| v1 annotated tag object | `42d2726b4febe495af69462284d8ece9ef070c57` |
| v1 commit | `c47a5eae91281790758b73ae1269d6a3f1386300` |
| v2 annotated tag object | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` |
| v2 commit | HEAD above |
| Tracked/staged diffs | Empty |
| Accepted files | 2,567; 871 tracked plus 1,696 accepted untracked |
| New non-ignored deliverables | Exactly the two named D5b.5a Markdown files |
| Protected trees | Strictly read-only; all six recorded reference hashes checked; no execution in either tree |

The working tree intentionally remains uncommitted with the earlier accepted
Phase III work. There is no staging, commit, tag, history rewrite, merge,
rebase, reset, cleanup or push. No Lean/import/verifier/dependency/source change
is made. The general finite reconstruction stays separate from Jordan/planar
embedding, proving STAR for an LLRR-selected Γ, origin/Born/Lost identification,
scale populations and asymptotic scaling. **Mandatory stop: D5b.5a only.**


### Completed specification-checkpoint verification

| Fresh audit | Result | Main + archived commands | Summary SHA-256 |
|---|---|---|---|
| before | PASS | 32 + 59 | `c96b01a21e4e4f16beea9956dd4ace4dcab77a570cae0514179ad7810a76805b` |
| after | PASS | 32 + 59 | `23ea0824a951ccf5b06ca56eb0676e6063e5a3902966d94514eb6c82db9b9c65` |

Both fresh inventories reproduce the accepted D5b.4c-b exact named/generated
types and dependency records. Their numerical totals remain **978 Phase III
names, 665 theorems, 1,282 Phase III records and 3,396 combined records**. All
2,114 non-Phase-III records, 738 original signatures, 1,552 original dependency
records and 871 committed archive blobs are preserved. No proposed geometric
statement becomes a kernel theorem as a result of this baseline verification.

The final read-only completion check compares every one of the 2,567 accepted
file hashes, both annotated tag objects/targets, branch/HEAD/index, empty
tracked/staged diffs, and the exact untracked-file delta. Only these two new
Markdown deliverables are permitted. Their addition-equivalent whitespace
checks pass with empty diagnostics; exit code 1 from a no-index difference is
not treated as a whitespace failure. All earlier evidence remains untouched.

The final machine-readable record is
`.lake/phase3_D5b5a/20261015T184815Z/completion_results.json`, alongside the
accepted baseline manifest, finite-control inputs/results and before/after
preservation metadata. It records both document SHA-256 hashes, the unchanged
accepted inventory comparisons, source/evidence/output hashes and final Git
status. No third non-ignored deliverable is created.

**D5b.5a is complete for external review.** The new support/box/flanking/bin
results have paper-proof or stated conditional/finite-calculation status.
There are no new Lean theorems, imports or verifier changes. Stop here;
D5b.5b and all later implementation remain unauthorised.
