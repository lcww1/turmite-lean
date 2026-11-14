# Commission — bounded Lean milestone: the run-wise collision-difference constraint, its parity-count formulation and the conditional exclusion theorem (recorded verbatim)

Received 2026-11-14 12:54:25 GMT (the session transcript's stamp on the author's pasted message: 12:54:25.104Z). Recorded 2026-11-14 12:58:22 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before any Lean source or report was read for this milestone (only the header paragraph of the previous instruction record was looked at, for the format) and before any document or Lean file of the milestone was written. Its clock (`date -u`): at 12:56:23 its first reading, taken in the command of its preflight, which read HEAD `b7dcae9a89c5c3ec6d349a19e8f94c5d6abf3f23` on `lean/m6-finite-flux-2026-11-14`, repository root `/Users/liamwelsh/Claude/turmite-lean`, unfiltered working tree 17 untracked entries (the author's) and no tracked change, 71 local branches, 4,872 tracked files and no branch matching `lean/m6-collision-constraints*`; at 12:57:07 (the saved file's modification time) the commission was saved (280 lines, 12,150 bytes, sha256 `c44157ba2761b557b1b319627be9cafa657d69ec8ef0af735c17ef39f605da38`) and then compared by script with the session transcript's record of the paste (equal up to the final newline); at 12:57:46 (the reflog's time; its own reading just after the command: 12:57:56) the branch `lean/m6-collision-constraints-2026-11-14` was created from that baseline, alone in its command; in the command of this header it read 4 tags, no upstream, 1,514 untracked files with `-uall`, no tracked change, and the absence of the three new paths named in the commission's item 9. Everything below the rule is the commission exactly as pasted.

---

Begin a bounded Lean milestone: formalise the run-wise collision-difference constraint, its parity-count formulation, and the conditional exclusion theorem.

Work in:
/Users/liamwelsh/Claude/turmite-lean

Reviewed baseline:
b7dcae9a89c5c3ec6d349a19e8f94c5d6abf3f23

1. Protocol and scope

Confirm the repository root, HEAD and unfiltered working tree. Preserve all author material. Create a dedicated branch and record this commission verbatim with a clock reading before implementation.

Target Git operations explicitly at the repository. Do not push, tag or amend.

Preserve every existing definition and theorem statement, all frozen M6 documents, tools, plans, outputs, transcripts and hash lists, and every existing evidence archive.

Keep these reference trees untouched:
/Users/liamwelsh/Claude/vant-hunts
/Users/liamwelsh/Claude/Turmites

Lean proof development, compilation and the prescribed verification are authorised. Abstract symbolic reasoning and finite case proofs about definitions are authorised.

No concrete trajectory or candidate evaluation, hand-tracing of the blank walk, empirical run, Golly run, synthetic trajectory, extraction or Addendum 4 work is authorised.

Respect tool refusals. Do not route refused actions through another tool or filename. If a subagent encounters a delegation-specific write restriction, it should return the material and refusal to the orchestrating session.

This milestone covers N1 and Q_H from the corrected planar-enclosure report, together with their conditional exclusion consequence. It does not commission N2–N4, quadratic polarisation, a new independence witness or an example at an actual return.

2. Reuse the reviewed definitions

Read the relevant definitions and statements in:

- AdmissibleChange.lean
- ChangeClassification.lean
- ReflectionReturns.lean
- ReturnDataBridge.lean
- VisitFlux.lean
- VisitFluxSymbols.lean
- VisitFluxRuns.lean
- VisitFluxHistory.lean

All are under:
/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/

Read §5 and Appendix A.6 of the planar-enclosure report together with its appended corrections. Treat those passages as paper claims to prove, not as assumptions.

Use unchanged:

σ_r := lapIter r blank
V_r := visitedIter r blank emptyVisited

AdmissibleChange
changeMask
changedField
entryPair
alternatingSum
MaximalColumnRun
MaximalRowRun
historyParity
BlankReturnDataEq

At each cell x, let d₁(x), d₂(x) be δ on the two entry sides selected by entryPair (oddColour x), exactly as in changeMask.

Distinguish:
- addition of Parity values;
- their natural-number or integer representatives;
- ordinary integer sums of those representatives.

In particular, two labels equal to 1 contribute 2 to an integer sum even though their Parity sum is 0.

Use finite sums over List.range, with arbitrary integer coordinates and explicit casts. Retain length-zero cases in the algebraic statements.

3. Prove the exact symbol difference

For any symbol field σ and label change δ, define the integer contribution:

ε_σ(x) = 1 if parity (σ x) = 0, and −1 otherwise;
D_σ,δ(x) = ε_σ(x) if changeMask δ x, and 0 otherwise.

Prove the exact integer identity:

(changedField σ δ x).val − (σ x).val = D_σ,δ(x),

with both symbol representatives cast to Int before subtraction.

This identity needs no certificate, admissibility, actual return, reflection or oddness assumption. Derive it from the existing flip0/toggleOn definitions.

Lift it to the difference of alternating symbol sums on finite row and column intervals. Establish the needed finite-sum subtraction identities explicitly.

Do not use truncated natural subtraction.

4. Prove finite balance for the change labels

Prove the local integer identities for any δ that is constant on the tile arcs of tiling σ:

d₁(x).val + d₂(x).val
  = δ⟨x,north⟩.val + δ⟨x,south⟩.val
  = δ⟨x,east⟩.val + δ⟨x,west⟩.val.

Use the tile pairings and the reviewed entry-side convention.

With cross-consistency, derive the finite telescoping identity for these sums along a column, and the row counterpart. Retain both boundary terms.

For a column interval H(a) = (j, y₀+a), a<L, this must identify the alternating sum of d₁.val+d₂.val with:

δ⟨(j,y₀),south⟩.val
  − (−1)^L · δ⟨(j,y₀+L),south⟩.val,

in Int. Use west edges for the row version.

Then derive zero balance on an interval bounded by unvisited cells, using the unvisited_zero field of AdmissibleChange and cross-consistency. Restate it for the existing maximal-run predicates.

Do not assume this run balance as a new invariant. Do not require finite components, a list of residual curves, Jordan theory, a planar potential or a component enumeration: the finite local telescoping proof is the intended route.

The general helper statements should use only the hypotheses they need. Supply the explicit AdmissibleChange corollaries.

5. Derive the parity-count formulation Q_H

For a canonical finite row or column interval H, define:

M(x) := changeMask δ x
B(x) := d₁(x) = 1 ∧ d₂(x) = 1

Q_H(σ,δ) :=
  number of positions a<L with M(H(a)) and parity (σ(H(a))) = 1
  +
  number of positions a<L with B(H(a)).

Define q_H as the parity of this natural-number count, using the existing parity API.

These are counts of positions in the canonical interval. Do not silently replace the interval by an arbitrary list with unspecified ordering or multiplicity.

First prove the pointwise integer identity:

d₁(x).val + d₂(x).val = [M(x)] + 2[B(x)],

where brackets are 0/1 indicators.

Combine this with item 4 and ε_σ = 1 − 2[parity σ = 1] to prove the exact modulo-four reduction:

(Σ_{a<L} (−1)^a · D_σ,δ(H(a))) % 4
  = 2 · q_H(σ,δ).val,

with the right-hand side interpreted in Int.

Prove this under the explicit arc, cross and boundary conditions, and provide AdmissibleChange/maximal-run specialisations for both orientations.

Consequently prove:

signed change sum ≡ 0 modulo 4
  ↔ q_H(σ,δ) = 0
  ↔ Q_H(σ,δ) is even.

Also prove the failure form: q_H = 1 makes the signed change sum congruent to 2 modulo 4.

Explain why the alternating signs disappear only after this reduction modulo two. Do not drop them from the earlier integer identities.

A finite-sum polynomial expression for q_H may be used internally if convenient, but prove its equality with the commissioned count definition. Quadratic polarisation and classification of its kernel are deferred.

6. Instantiate at actual collisions

For two blank returns r and s, set:

δ(q) :=
  historyParity blank blank_blockAligned r q
  +
  historyParity blank blank_blockAligned s q.

Under the existing odd-return and BlankReturnDataEq hypotheses, derive:

- equality of the visited sets;
- equality of the full rotor fields;
- equality of the complete stored records;
- AdmissibleChange σ_r V_r δ;
- σ_s = changedField σ_r δ.

Use the reviewed bridge and classification theorems. Do not add these conclusions as extra premises of the public collision theorem.

For every maximal row or column run H of V_r, prove:

Σ_{a<L} (−1)^a · D_σr,δ(H(a)) ≡ 0 modulo 4,

then q_H(σ_r,δ) = 0 and Q_H(σ_r,δ) is even.

Derive the first congruence by applying the reviewed symbol run-balance theorem at BOTH returns, transporting the run along the actual visited-set equality, and using the exact symbol-difference identity.

Keep both original absolute indices throughout. Do not restart the walk at σ_r.

The underlying algebra does not require r<s or oddness. Keep those out of helpers where unnecessary. The public collision corollary should match the reviewed collision interface; do not weaken its conclusion or assume equal labels.

Include an actual-walker restatement through W_returnTime at the original blank start. No new identification of abstract lap visits with natural-number departure counts is needed.

7. Prove conditional exclusion with its exact scope

For any blank return r, an admissible change

hδ : AdmissibleChange σ_r V_r δ,

and a maximal row or column run H of V_r with

q_H(σ_r,δ) = 1,

prove:

¬ ∃ s : Nat,
    lapIter s blank = changedField σ_r δ
    ∧ visitedIter s blank emptyVisited = V_r.

Derive this by contradiction from run balance at r and the proposed return s. The base return need not be odd, the proposed return need not be odd, and no ordering of r and s is required.

Also give the signed-congruence failure version, or an explicit equivalence showing it is the same criterion.

This theorem excludes an alternative WITH THE SAME VISITED SET. It does not exclude the changed symbol field from occurring with a different visited set.

Do not claim:
- that some admissible change at an actual return has q_H = 1;
- that a request, twin or collision exists;
- that all nonzero admissible changes violate the criterion;
- that every alternative satisfying all run constraints is reachable;
- determination or non-determination on R.

An arbitrary δ with q_H = 1 cannot by itself refute BlankReturnDataEq r s unless the required field identity connects that δ to s. Keep that dependency explicit in any corollary.

8. Verification and preservation

Use a small additive set of modules under:
/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/

Permitted changes to existing files:
- imports in All.lean;
- the regenerated theorem-statement probe;
- minimal verifier registration and archive-protection additions.

No existing report needs editing for this commission. If a discrepancy is found, record it precisely in the new report rather than silently revising the old text.

Before writing verification outputs, inventory and hash all existing evidence and scratch-proof archives, including the finite-flux evidence. Derive current counts from the repository.

Use a fresh, absent destination:
/Users/liamwelsh/Claude/turmite-lean/docs/m6_collision_constraints_evidence/

Follow the repository’s compilation, lake build and verification requirements. Rehearse refusal cases on a scratch replica. Preserve every prior named signature and kernel-audit record with unchanged content and standard foundations only.

Check the principal statements independently of their proofs. Include negative controls that detect, at minimum:
- an incorrect sign in the symbol difference;
- omission of the both-arcs term;
- dropping the boundary conditions from label balance;
- omission of the same-visited-set restriction from exclusion;
- adding the desired collision conclusion as a premise.

Negative controls must validate statement checks or proof dependencies; they must not evaluate concrete trajectories or candidate configurations.

Reproduce the existing root verification outputs on a scratch copy and compare them with the preserved originals.

No sorry, admit, new axioms, native_decide or equivalent shortcuts. Investigate unexpected dependency or equation records rather than relaxing preservation checks. Retain failure logs and report reruns honestly.

9. Report, commit and stop

Add:
- docs/m6_collision_constraints_instruction_verbatim.md
- docs/m6_collision_constraints_report.md
- docs/m6_collision_constraints_evidence/

These paths are relative to /Users/liamwelsh/Claude/turmite-lean.

The concise report must distinguish:

- unconditional finite symbol arithmetic;
- label balance from arc/cross consistency and zero boundaries;
- the equivalence between N1 and Q_H;
- the actual-collision specialisation with derived assumptions;
- the conditional exclusion theorem and its same-visited-set restriction;
- what remains unproved about alternatives at actual returns.

Provide exact theorem names, assumptions, correspondence and verification results. State explicitly whether every commissioned conclusion closed.

If a conclusion fails, report the precise obstruction. Do not silently weaken it, replace it with an assumed property or broaden the task to find examples.

Commit only authorised paths locally, without pushing, tagging or amending.

Stop after the verified hand-back. No empirical execution, further milestone, operational integration, residual elimination or Addendum 4.
