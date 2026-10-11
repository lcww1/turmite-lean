# Initial Truchet Lean programme — closure report

2026-10-11. **The original A, B1, B2, C1 and C2 programme is complete within its declared finite combinatorial scope.** The closure audit reproduced the complete verification and preserved the C2 statement/dependency baseline exactly. No mathematical Lean source, research manuscript, simulation, historical milestone report, commit, branch or tag was changed by this audit.

## Verified scope

The accepted core proves tagged alternating-cycle and unordered product-orbit-pair structure; extracts finite half-edge segments from actual lattice connectivity; reconstructs exactly the new curve classes meeting a finite exchanged-cell set; preserves unaffected classes; recovers exact integer boxes of arc-supporting cells; and proves the join/split ledger, event total and individual order independence for actual sequential switches of both arcs of each physical tile.

The target curve classes and arc supports are defined independently of the skeleton. The reconstruction bijection and support identities are proved from connectivity, not supplied as assumptions. The word “actual” throughout this report refers to that independently defined lattice model; continuous quarter-circle and dynamical interpretations require additional bridges.

Principal results are [TurmiteLean.AlternatingGraph.componentOrbitPairBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/OrbitCorrespondence.lean:306), [TurmiteLean.Reconstruction.reconstructionBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/ReconstructionBijection.lean:34), [TurmiteLean.BoundingBoxReconstruction.bounding_box_reconstruction](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/BoundingBoxReconstruction.lean:146), [TurmiteLean.JoinSplitIdentity.endpoint_identity_nat](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/JoinSplitIdentity.lean:93), [TurmiteLean.JoinSplitIdentity.endpoint_identity_int](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/JoinSplitIdentity.lean:98) and [TurmiteLean.JoinSplitIdentity.individual_counts_order_independent](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/JoinSplitIdentity.lean:122). See [formal_theorem_catalogue.md](/Users/liamwelsh/Claude/turmite-lean/docs/formal_theorem_catalogue.md) for mathematical statements, exact hypotheses, copied signatures and a dependency diagram.

## Exact mathematical assumptions and count convention

- An old configuration T assigns one of the two physical tile pairings to each integer cell.
- F is a finite list of distinct cells; M=|F|. There are 4M labelled cell-side half-edge ports, 2M surviving segments including empty ones, and 2M new local matching edges.
- B1/B2/C1/C2 geometric reconstruction assumes h=`SegmentExtraction.Terminates T F`: every outgoing old port trajectory eventually returns to F. The theorem [TurmiteLean.SegmentExtraction.finite_affected_implies_termination](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/SegmentExtraction.lean:23) derives h from finite old affected half-edge components. It does not derive that finiteness from rotor support or LLRR dynamics.
- C2 additionally takes an `Order F`, a duplicate-free enumeration of F. Each intermediate tiling agrees with T outside F; the fixed S and current local pairing reconstruct all classes meeting the fixed full F, not just the switched prefix.
- Unaffected preservation does not need termination. A's generic component/orbit-pair bijection does not need finiteness; its alternating-cycle presentation does.

Writing A_all for the old F-affected count and B_all for the new F-affected count, the kernel accepts B_all+J=A_all+splitCount, J−splitCount=A_all−B_all over integers, and J+splitCount=M. The individual join and split totals are invariant under exchange order. Generic half-sum/parity/absolute-bound formulae are paper consequences, not named formal theorems in this baseline.

## Reproduced verification and stability

| Item | Reproduced result |
|---|---|
| Lean | 4.34.1, arm64-apple-darwin24.6.0; commit 5045d0056413266e57c625dcd7c365b10e377c52 |
| Lake | 5.0.0-src+5045d00 |
| Dependencies | Lean and its standard library only; Lake manifest has no external packages |
| Lake build | Success, 35 jobs |
| Verification sources | 36 Lean files in the script's scan, including root import file, Basic scaffold and verification Lean scripts |
| Named library signatures | 738; byte-identical to frozen C2 inventory |
| Transitive kernel records | 1,552, including generated constants; byte-identical to frozen C2 inventory |
| Prior C1 preservation | 548 signatures and 1,198 dependency records preserved by the existing check |
| Foundations | Only propext, Classical.choice and Quot.sound; no custom/proof-placeholder dependency |
| Proof-source scan | No sorry, admit, native_decide, axiom, unsafe or implemented_by tokens in delivered/scanned Lean sources |

The first closure build and full verification succeeded. The final post-documentation run and change/citation checks are recorded in [closure_verification_log.md](/Users/liamwelsh/Claude/turmite-lean/docs/closure_verification_log.md), with full timestamped command outputs and frozen inventories under [closure_evidence](/Users/liamwelsh/Claude/turmite-lean/docs/closure_evidence). The audit counts are different inventories: 36 scanned files, 738 explicitly named library declarations and 1,552 namespace constants. They must not be conflated with 1,552 independent mathematical theorems.

Kernel verification checks proof terms against the stated types and standard foundations. The additional proof-source review checked the construction of endpoints, connectivity reflection, arc-support hulls, intermediate reduction, orientation exclusion, local surgery and the ledger. The manuscript correspondence review checked models, hypotheses and interpretations. None of these establishes an independently formalised analytic/dynamical bridge, and this audit is not a second independent proof implementation.

## Manuscript reconciliation and limits

The detailed [manuscript_lean_correspondence.md](/Users/liamwelsh/Claude/turmite-lean/docs/manuscript_lean_correspondence.md) maps 62 claims against 49 exact source ranges, using the corrected §12gj v2 half-edge convention and §12gn/referee4 repairs. The older midpoint-port blind derivation is documented as superseded. Every status distinguishes full formalisation, conditional formalisation, related/derived form, unformalised content and ambiguous wording.

The main unresolved boundaries are:

1. **Lost/Born°/origin and global/binwise populations.** The formal population is F-affected classes. No origin marker, dynamics, lap parity, nonblank eligibility, Fresh or diameter-bin histogram is defined. The substitutions A_all=1+#attached and B_all=1+#Born° are not Lean theorems; neither are the downstream q_k identities. M=0 has zero affected classes and requires a separate branch.
2. **Closure and topology.** Finite old affected components imply termination, but finite-rotor-support closure and analytic/Jordan embeddings remain external manuscript arguments. General configurations need not terminate.
3. **Boxes and bins.** C1 is exact for integer arc-supporting cell coordinates, including blank cells. It does not equate those boxes with physical squares, continuous arcs or historical visits. Diameter/bin functions are not formalised. Strict box growth alone need not change a bin.
4. **Later interval/hypergraph claims.** S3 legal minimality constructions, corrected whole-retention S5′, single-Q-orbit box decoration, commuting switch factorisation, interval linking, hypergraph locality/additivity, chord topology, flanking-bin criteria and Q̂ on 2M segments remain outside A–C2.
5. **Notation requiring review.** P4's literal full-Q “cycles” wording conflicts with P1's two-orbit-per-curve convention unless it means orbit pairs or a restricted permutation. Some version labels and mixed midpoint/half-edge wording remain stale. Born/Born° and Q/split-count naming need consistent presentation.

No mathematical defect was found in the accepted structural reconstruction, exact box hull or repaired physical ±1/count-sign statements. Counterexamples in the existing library substantiate the boundary checks: arbitrary nontermination, abstract neutral matching surgery, shared arcs at one cell, empty/all/omitted exchanged-cell box shortcuts, and different intermediate traces for two orders. The cell-set example in [reconciliation_issues.md](/Users/liamwelsh/Claude/turmite-lean/docs/reconciliation_issues.md) illustrates the bin-threshold issue on paper and is not represented as a legal-configuration/kernel counterexample.

## Handoff and archive recommendation

The verified A–C2 **working-tree snapshot** is ready for a scoped archive after review of the closure record. It is not yet a committed or tagged release: recorded HEAD is `8b26125b14e9ddb8d099678009fa9178a42a6975`, the tree was already dirty, and most mathematical modules, reports and scripts are untracked. HEAD alone therefore does not reproduce the verified programme. The pre-audit and final file hashes, source/signature/dependency inventories, toolchain and command logs identify the actual baseline.

Recommend a future archive containing all A–C2 source modules, config, scripts, milestone records and this closure evidence, with explicit scope qualifications. Creating a commit or tag requires the user's separate approval and review of the pre-existing untracked additions. No Git state mutation was performed here. Manuscript proposals are **PROPOSAL — NOT APPLIED**, stored only in [reconciliation_issues.md](/Users/liamwelsh/Claude/turmite-lean/docs/reconciliation_issues.md).

The next useful review is of the population/origin bridges and the P4 orbit notation before using this formal core as evidence for global population or Milestone 4 statements. That is a recommendation only. This task ends at documentation and reconciliation; no new Lean milestone, simulation run or reference patch has begun.
