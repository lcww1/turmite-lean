# Lean parity-certificate milestone — the author's instruction (verbatim)

Received 2026-10-20 at 22:42 BST by the clock (the vant-hunts living record is read-only under this assignment, so the instruction is recorded here, inside turmite-lean, in the spirit of the standing protocol).

---

Begin a bounded Lean parity-certificate milestone following the corrected M7 documents. Implement and prove the certificate propagation lemma P0′, edge-parity transport P1, and the two affine decision formulas. Complete this scope with kernel-checked proofs and an honest manuscript correspondence report.
Work in `/Users/liamwelsh/Claude/turmite-lean`. Read its applicable AGENTS.md instructions and inspect the current state. The reviewed Lean baseline is `e744c53`; preserve intervening work and pre-existing untracked material. Use a dedicated branch, without resetting, cleaning, stashing, amending earlier commits or pushing.
All writes, build outputs, logs and records for this assignment must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including their Git metadata.
Authoritative M7 inputs are version 4 at vant-hunts commit `81857bb`:

* `M7_PARITY_REDUCTION.md`, SHA-256 `fee7c3b1f3622ce265acd2be35fe5b4c6244def88ee88617e534325ad8d2a118`
* `M7_DEPENDENCY_AUDIT.md`, SHA-256 `6fd49640d5f0e809aaf1ce06480993b2128d43e3acccd558af74b4ce35458e3a`
* MECHANISM.md §12il and the correction archive, with THEOREM.md and the relevant Addenda read as needed.

Check these inputs before relying on them. If the current files differ, identify the difference without resetting or modifying them.
There is one known record discrepancy: §12il(2) briefly says an anchor-free curve passes every decision cell once, although the final theorem correctly restricts that statement to the cells used in its two cases. Use the qualified theorem. Note this discrepancy in the new Lean correspondence report; do not edit the protected living record.

1. Establish a faithful certificate model.

Inspect and reuse the existing lattice half-edges, cross map, tile pairings, curve connectivity and orientation definitions, especially:

* `TurmiteLean/TruchetTiles.lean`
* `TurmiteLean/TilingConnectivity.lean`
* `TurmiteLean/TruchetOrientation.lean`
* Relevant exchanged-cell machinery.

Add new modules rather than redesigning the established foundation. Preserve existing theorem meanings, archived evidence and release records.
Represent symbols modulo 4 and parity modulo 2 using suitable existing Lean types. Document all representation choices and conversions.
A certificate must express:

* Consistent labels on the two half-edge representatives of a physical edge.
* Constancy along tile arcs, hence along curve components.
* The cell equation (PI): symbol parity equals the sum of the labels on the cell’s two arcs.
* The distinguished origin-curve label and the zero condition through unvisited cells.

Prove the relationship between edge labels and curve labels. Do not substitute a new abstract graph for the existing Truchet geometry without a proved correspondence.
Define the bounded lap operation precisely: traversal of one distinguished curve, visit multiplicities, symbol increments, the resulting rotor/tile configuration, visited-set update and edge-crossing update. Derive local exchange behavior from these definitions where possible.
The full walker/history bridge is outside this milestone. Any traversal premises supplied instead of that bridge must be explicit, minimal and identified as assumptions. Neither certificate preservation nor the desired decision formulas may be fields assumed by a “valid lap” structure.

2. Prove P0′.

For the update

```
τ′(e) = τ(e) + [e lies on Γ_j]  (mod 2),
```

prove:

* Compatibility with the new tile pairing and constancy along every new curve.
* Preservation of (PI).
* The distinguished next curve’s label changes from j mod 2 to j+1 mod 2.
* Labels remain zero through cells outside the updated visited set.
* A cell passed twice by the next distinguished curve has even symbol.

Handle zero, one and two visits explicitly, including the switched-cell cases. Prove the needed flip-law consequences from the symbol and certificate equations.
An explicitly defined common distinguished edge may identify the next origin curve. Explain its correspondence with the manuscript’s origin/axis edge. Do not import the BAς reflection certificate into this general certificate argument.

3. Prove P1.

For a cell untouched by every intervening lap, prove:

* Its symbol and tile remain unchanged.
* Each of its four edge crossing counts remains unchanged, when counts are represented.
* The initial and final curve labels through each unchanged arc agree.

Include the one-lap result and its finite-interval iteration. Curves may change elsewhere: do not assume the initial and final components are equal as sets.
If proving the count statement, use explicitly defined crossing counters and their recurrence. Distinguish these abstract counters from actual walker-history counts until that bridge is formalised. Do not label a parity-only theorem as the entire count statement of P1.

4. Prove the affine decision formulas.

First prove the general cell identity with a known role-arc label. Then derive the manuscript-facing instances:

```
node (7′):  p′(y) = τ_i(K_i(b_y))
node (11′): π′(z) = 1 + τ_i(K_i(b_z))  (mod 2).
```

Make all tilings, times, unchanged-cell hypotheses and role incidences explicit. Derive companion label 0 and fossil label 1 from the appropriate lap parity, exchange rule and certificate, then transport them using P1.
A generic lemma that assumes “role label = 0/1” is useful, but alone does not establish the manuscript correspondence. Prove the supporting role-label results.
State any remaining bridge from the concrete M6 decision domains as an explicit limitation. Do not claim the entire M6 transducer has been formalised.
Preserve the corrected residual convention: B supplies τ, the cache stores τ, and node (11′) returns 1+τ. These proofs do not eliminate B or settle the residual on R.

5. Verification and deliverables.

Use the existing Lean toolchain and standard library. Avoid new dependencies.
All completed theorem files must compile. Follow the repository’s required compilation/build checks after substantial results. Add a dedicated verification entry point and kernel dependency audit for the new declarations, and run the relevant existing preservation checks.
No sorry, admit, project-specific unproved axioms, native_decide or equivalent proof bypasses in final deliverables. Kernel-checked finite case analysis is permitted.
Deliver:

* The new Lean modules and minimal build integration.
* Exact theorem statements and assumptions.
* A correspondence report distinguishing definitions, explicit premises, proved results and unformalised bridges.
* Build and kernel-audit evidence.
* A concise remaining-work list.

Do not expand into the twin necessity theorem, P3, the complete anchor algorithm, full walker reachability or residual elimination on R. If a genuine proof obstruction appears within scope, preserve the compiling results and report the exact obstruction without weakening definitions silently or assuming the conclusion.
No empirical work is authorised: no validator, preflight, replay, simulation, witness generation, benchmark, dump reads, witness-statistic recomputation or authorisation token. Lean compilation and proof verification are authorised.
Preserve every frozen M6 file and all M7 source documents, records and archives. Do not begin Addendum 4.
Commit only explicit authorised Lean paths on the dedicated branch; do not push. Finish with the commit hash, proved theorem signatures, verification results and the precise remaining bridge to the dynamical programme. Stop there.
