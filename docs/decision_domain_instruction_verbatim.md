# Lean M6 decision-domain extraction milestone — the author's instruction (verbatim)

Received 2026-10-21, before 12:34 BST (the clock at the first command of the assignment); recorded inside turmite-lean, the vant-hunts living record being read-only under this assignment.

---

Begin the Lean M6 decision-domain extraction milestone. Derive the hypotheses of the existing node-(7′) and node-(11′) formula theorems from faithfully defined M6 decision domains, then connect the resulting formulas to actual crossing history.
Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is `c298b21`, including the verification-path correction `21cd345`. Preserve intervening work and pre-existing changes. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including their Git metadata.
Read as authoritative references:

* M6_DEPENDENCY_GRAPH.md §0 and nodes (4)–(11).
* The corrected M7_PARITY_REDUCTION.md version 4, particularly §1.3.
* Relevant definitions in the frozen M6 validator, by static source inspection only.
* The existing Parity decision, return, history and finite-support modules.

Use the corrected M7 statements where historical M6 wording needs qualification. Do not modify any reference file.

1. Define the semantic objects with exact times.

Work initially with block-aligned L²R² starts and an odd return index i. Use the proved correspondence between actual return states and `lapIter`.
Define:

* Origin curves Γ_j and their cell sets and pass multiplicities.
* Exchange sets F_j.
* Singly passed exchanged sites of lap j.
* Companion components through those sites’ other arcs, in the tiling at T_j.

For odd i, match M6’s indexing precisely:

* A_i: companions attached at lap i, in the T_i tiling.
* Φ_i: fossils attached at lap i+1, in the T_{i+1} tiling.
* A_{i+2}: companions attached at lap i+2.
* Φ_{i+2}: fossils attached at lap i+3, in the T_{i+3} tiling.

Define these objects from geometric incidence and the exchange rule. Do not define them by their desired parity labels.
Represent arcs using the existing tile/half-edge conventions. Allow two arcs of a cell to belong to one component, and allow both arcs to be fossil arcs. Do not impose unjustified uniqueness of companion or fossil components.

2. Define the stored parity domain faithfully.

Use M6’s stored domain:

```
Π_i = cells(Φ_i) \ (cells(Γ_i) ∪ cells(Γ_{i+1})),
```

with stored π_i equal to σ_i modulo 2 on that domain.
This is the stored superset. Do not replace it by its intersection with Γ_{i+2}, by U_i, or by a narrower population from another paper.
Define:

```
K2_i = cells(Γ_i) ∪ cells(Γ_{i+1}) ∪ Π_i,
```

and prove its equality with:

```
cells(Γ_i) ∪ cells(Γ_{i+1}) ∪ cells(Φ_i).
```

Define only the semantic state projection needed for this milestone. Where parity is described as recoverable on K2, justify recovery from the listed stored pass counts, exchange sets and π. Do not add the full symbol field or global crossing labels as stored state fields.
This is semantic extraction, not an implementation or correctness proof of the complete transducer.

3. Prove the geometric and untouchedness facts.

Prove the incidence/confinement lemmas needed to establish:

```
cells(Γ_{i+2}) ⊆ cells(Γ_{i+1}) ∪ cells(Φ_i),
```

and to identify the role arc of a Γ_{i+3} cell outside Γ_{i+2} with a lap-(i+2) attached companion.
Consider a general one-lap confinement lemma: after switching the exchanged cells, the new origin component is contained in the old origin component together with the companions attached at singly passed exchanged sites. Existing connectivity and switch results may provide a direct proof.
Do not assume the segment lemma as an unproved bridge. If reusing Phase-3 results, discharge their termination, STAR or other structural premises explicitly.
Derive unchanged symbols, tiles and arcs at the relevant cells using P1 and exact lap updates. Untouchedness must be proved from domain membership, not included as an extra field in a decision-domain definition.

4. Extract the two decision contexts.

Define the unknown node-(7) cell domain by the actual M6 conditions:

```
y lies on Γ_{i+3}, is passed once,
lies outside cells(Γ_{i+2}),
and lies outside K2_i.
```

From those conditions derive:

* Untouchedness during laps i, i+1 and i+2.
* A role arc on a lap-(i+2) attached companion.
* An exchanged singly passed attachment site and the required curve-incidence witness.
* The other arc, with the exact side-distinctness premises required by `node7_formula`.

Define the unknown node-(11) domain by:

```
z ∈ Π_{i+2} and z ∉ K2_i,
```

where Π_{i+2} uses the actual lap-(i+3) fossils and excludes Γ_{i+2} and Γ_{i+3}.
Derive the corresponding untouchedness, fossil-site incidence and other-arc premises for `node11_formula`.
The other arc may itself be a fossil arc. Do not exclude the C2 case or assume distinct role and other components.
Do not strengthen these domains by inserting the conclusions being extracted. No domain structure may assume the desired parity formula, role label or untouchedness.

5. Apply the existing formulas to actual history.

Prove manuscript-facing theorems for every cell in these domains:

```
node (7′):
parity of σ_{i+3}(y)
  = crossing parity at T_i of y’s other arc;

node (11′):
parity of σ_{i+2}(z)
  = 1 + crossing parity at T_i of z’s other arc.
```

Instantiate the existing formula theorems using the extracted witnesses and the odd-return certificate. Then use `stageCertificate_eq_history` to express the results in terms of actual crossing counts.
Handle index shifts, certificate origin-label casts and unchanged-arc identifications explicitly. Include the node-(7) interpretation as membership in F_{i+3}, and a blank-start corollary.
Keep the class claim exact: these results concern actual returns of block-aligned starts. Do not promote them to arbitrary class-𝒜 configurations without a separate proof.

6. Verification, preservation and reporting.

Add new modules and minimal build integration. Preserve existing definitions and theorem meanings.
Use the corrected verifier with a genuinely fresh evidence destination. Extend its protected archive list to include the completed verification-path and return-induction evidence directories; preserve every earlier evidence archive byte-for-byte. Retest relevant refusals on scratch copies only.
All completed theorem files must compile. Follow AGENTS.md’s build requirements and run the relevant preservation checks and kernel dependency audit. No sorry, admit, project-specific unproved axioms, native_decide or equivalent proof bypasses.
Deliver:

* Exact object and domain definitions.
* The geometric incidence and untouchedness proofs.
* Domain-to-formula extraction theorems.
* Actual-history versions of both decision formulas.
* A correspondence report with source locations, assumptions, verification evidence and remaining gaps.

Do not claim the full M6 transducer, its query policy or its causal implementation has been formalised. Do not begin the twin theorem, anchor search, residual elimination on R, trajectory dilation or Addendum 4. These formulas do not remove residual input B or establish closure or necessity on R.
Preserve all frozen M6 files, M7 manuscripts, research records and archives. Do not append to the protected living record.
No empirical execution is authorised: no sample trajectory evaluation, simulation, validator, preflight, replay, witness generation, benchmark, binary dump read, witness-statistic recomputation or token use. Do not import or execute the frozen validator. Generic Lean proofs, compilation and scratch verification-path checks are authorised.
Commit only explicit authorised Lean paths, without amending or pushing. Finish with the commit hash, proved domain-to-history statements, verification results and remaining gaps. If an obstruction remains, report it precisely and retain compiling partial results without silently narrowing the domains. Stop there.
