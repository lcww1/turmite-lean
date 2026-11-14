# Commission — bounded paper-only milestone: the simultaneous run constraints q_H(δ) = 0, structural zero-forcing conditions and surviving changes (recorded verbatim)

Received 2026-11-14 16:33:37 GMT (the session transcript's stamp on the author's pasted message: 16:33:37.652Z). Recorded 2026-11-14 16:37:22 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before any Lean source, report or evidence file was read for this milestone (only the header paragraph of the previous instruction record and the orchestrating session's own protocol notes were looked at, for the format) and before any document of the milestone was written. Its clock (`date -u`): at 16:34:02 its first reading, taken in the command of its preflight, which read HEAD `89e3e8880bf5a2347c9b730940c2cb581835897b` on `lean/m6-collision-constraints-2026-11-14`, repository root `/Users/liamwelsh/Claude/turmite-lean` and an unfiltered working tree of 17 untracked entries (the author's) with no tracked change; at 16:35:37 (the saved file's modification time) the commission was saved (237 lines, 12,470 bytes, sha256 `26b3318d1cf34fb39b2a8119c69973d0edbe09ab7ac6eb0ec7938a0495917ef0`) and then compared by script with the session transcript's record of the paste (equal up to the final newline; in the pasted message the text stood between two lines of three backticks, a code fence that is not part of the commission and is not reproduced below); between 16:36:38 and 16:36:45 the baseline was hashed (4,907 tracked files; the 87 tracked archive directories under `docs` with 4,339 files; the author's 1,514 untracked files) and the state read: 72 local branches, 4 tags, no upstream, no branch matching `lean/m6-simultaneous*`, the two new paths named in the commission's item 9 absent; at 16:36:50 (the reflog's time; its own reading just after the command: 16:36:56) the branch `lean/m6-simultaneous-run-constraints-2026-11-14` was created from that baseline, alone in its command. Everything below the rule is the commission exactly as pasted.

---

Begin a bounded paper-only milestone: analyse the simultaneous run constraints q_H(δ) = 0, seeking structural conditions forcing δ = 0 or identifying nonzero changes that survive every constraint.

Work in:
/Users/liamwelsh/Claude/turmite-lean

Reviewed baseline:
89e3e8880bf5a2347c9b730940c2cb581835897b

1. Protocol and boundaries

Confirm the repository root, HEAD and unfiltered working tree. Preserve the author’s untracked material. Create a dedicated branch and record this commission verbatim with a clock reading before substantive work. Target Git operations explicitly at the repository.

This is a paper-only investigation. Reading existing Lean sources, reports and evidence is authorised. Abstract symbolic deductions and proofs for quantified configurations are authorised.

Do not:
- change any existing Lean definition, theorem, script, report or evidence;
- compile Lean, run a verifier or create a new Lean proof;
- evaluate a concrete trajectory, return, symbol field, candidate, twin or label assignment;
- hand-trace the blank walk, enumerate cases computationally, run a solver or perform an empirical/Golly run;
- begin extraction, operational integration, residual elimination or Addendum 4.

Preserve every frozen M6 file and every existing evidence and scratch-proof archive. Keep these reference trees untouched:
/Users/liamwelsh/Claude/vant-hunts
/Users/liamwelsh/Claude/Turmites

Use the reviewed material already in turmite-lean. Respect tool refusals; do not route refused actions through another tool or filename.

2. Establish the exact mathematical problem

Read the relevant definitions and results in:

- AdmissibleChange.lean
- ChangeClassification.lean
- ReflectionLabels.lean
- SymmetricPair.lean
- ReflectionReturns.lean
- ReturnDataBridge.lean
- ReturnDataInjectivity.lean
- ReturnSeparation.lean
- ChangeSymbols.lean
- ChangeLabelBalance.lean
- ChangeParityCount.lean
- CollisionRunConstraints.lean

These are under:
/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/

Read the corrected planar-enclosure report and the finite-flux and collision-constraints reports. Cite the existing statements precisely. Treat unformalised passages as claims to analyse, not as established lemmas.

Fix an actual blank return r:

σ_r := lapIter r blank
V_r := visitedIter r blank emptyVisited
λ_r := historyParity blank blank_blockAligned r.

For a label change δ, use unchanged:

AdmissibleChange σ_r V_r δ
changeMask δ
changedField σ_r δ
columnChangeParity
rowChangeParity
MaximalColumnRun
MaximalRowRun.

Let Z_r be the condition that q_H(σ_r,δ) = 0 for every maximal row run and every maximal column run of V_r.

Keep the permitted classes of changes explicit:

A. admissible changes;
B. admissible changes invariant under the repository’s exact reflection;
C. changes in B that also vanish on every component meeting the mirror line.

The reviewed actual-collision classification supplies the restrictions needed by an actual difference of two odd blank returns. Verify exactly which restrictions it supplies.

Do not assume B and C coincide. If one restriction follows from the others, prove that deduction. A proposed survivor that violates a necessary actual-collision restriction is not a survivor of the full collision problem.

Study the strongest justified domain relevant to actual collisions, while stating which results also hold in A or B.

3. Reduce the constraints to finite algebra

Give a paper proof that the potentially nonzero component labels can be represented by finitely many binary variables at this fixed return.

Derive finiteness from the existing visitedness/component results and the zero conditions. Do not assume an enumeration, computable presentation or state-derived budget.

Specify:
- the component represented by each variable;
- which components are forced to zero by each anchor condition;
- the additional effect of the mirror-line condition;
- how reflection identifies variables;
- how self-mirror components are treated;
- how the resulting variable assignments correspond to allowed changes.

Prove both directions of the claimed correspondence. Do not silently omit components or count a mirror pair twice.

This is a mathematical finite representation, not an executable procedure or a new operational interface.

For each run, derive its equation in those variables from the existing count definition of q_H. Distinguish incidence counts modulo two from integer counts and distinguish the two arcs at a cell from two distinct components: both arcs may belong to the same component.

Use the actual reflection map. Do not discard allegedly mirrored or duplicate equations until their equivalence has been derived, including any reversal of interval order.

4. Derive and interpret the quadratic structure

Derive the finite polynomial expression from the reviewed definition, rather than introducing a replacement definition without a correspondence proof.

With d₁,d₂ the two entry-side changes and π(x)=parity(σ_r(x)), investigate the expression over F₂:

q_H(δ) = Σ_{x∈H} [π(x)(d₁(x)+d₂(x)) + d₁(x)d₂(x)].

Prove its correspondence with the natural-number count Q_H and its parity.

Derive the polarisation identity, including the exact bilinear term:

q_H(δ+η) + q_H(δ) + q_H(η)
  = Σ_{x∈H} [d₁(x)e₂(x) + e₁(x)d₂(x)].

State the hypotheses needed for the changes and their sum to remain in the chosen admissible class.

Account for Boolean identities such as z²=z when two arc variables represent the same component or mirror orbit.

Do not call the simultaneous zero set a vector-space kernel unless closure under addition has been proved. A quadratic zero set need not be a subspace. Full rank of a linear part alone is not a proof of uniqueness for the quadratic system.

Use the certificate cell equation and the reviewed label-balance identities to simplify coefficients where justified. Check whether any apparently new relation is already a consequence of those equations.

5. Seek conditions that genuinely force zero

Look for structural sufficient conditions under which every allowed δ satisfying Z_r is zero.

Prefer conditions stated in terms of the finite component/run incidence structure and its specified coefficients. Possible proof routes include successive elimination, a run isolating one remaining variable, or a justified triangular structure. These are suggestions, not assumptions about actual returns.

For each proposed condition:

- state it precisely;
- prove that it forces δ=0;
- identify whether it uses full symbol parities or actual history labels;
- distinguish a checkable finite algebraic condition from an established property of all actual blank returns;
- explain whether any existing theorem supplies it.

Do not disguise the desired conclusion as a hypothesis. “Every nonzero change violates some run” is a reformulation of the target, not a structural explanation.

Do not count the case with no free variables as new progress without saying so.

Give the conditional bridge to determination on paper. In particular, verify the route:

actual collision
→ the reviewed admissible, reflection-compatible, line-vanishing difference δ
→ Z_r
→ δ=0 under the proposed structural condition
→ equal symbol fields
→ equal return indices through the reviewed field-injectivity theorem.

State exactly what would have to hold at all relevant odd returns to obtain OddBlankReturnDataInjective. Do not claim that universal condition has been established unless it has.

6. Seek surviving changes and identify the level of the result

Investigate whether identifiable nonzero changes necessarily satisfy all run equations, or whether explicit structural conditions guarantee such survivors.

Possible candidates include changes on one component, one mirror orbit, or a specified collection of components. Do not assume that any of these survives. Account for interactions between changed components and the both-arcs term.

Symbolic constructions for quantified configurations are authorised. Concrete lattice configurations, numerical return examples, evaluated assignments and computational searches are not.

For any survivor, establish:
- that the change is nonzero;
- admissibility and every reflection/axis restriction being imposed;
- q_H=0 for every row and column run, not merely selected runs;
- whether its hypotheses are realised, assumed, or still unproved at actual returns.

Keep these levels distinct:

(i) an abstract finite binary incidence system;
(ii) a certified lattice configuration satisfying the stated geometric hypotheses;
(iii) an actual blank return with an allowed nonzero change;
(iv) two actual blank returns producing a permitted-data collision.

A result at one level does not establish the next. An abstract incidence example must not be presented as a lattice example without a realisation argument. A certified alternative at an actual return is not thereby another actual return.

Even a genuine survivor at level (iii) would show only that these run constraints do not exclude that alternative. It would not prove a collision or non-determination.

If the analysis instead shows that a proposed surviving direction fails, identify the exact run equation or hypothesis responsible.

7. Assess what the constraints add

Give a direct assessment of whether the simultaneous equations are:

- independent additional restrictions on the permitted changes;
- partially redundant;
- automatically satisfied on an identifiable class;
- sufficient under a new structural hypothesis;
- or insufficiently understood to decide any of these at actual returns.

Separate proved deductions from conjectures and unsuccessful approaches.

Pay particular attention to access assumptions. The coefficients may use symbol parities or actual history labels unavailable in the permitted M6 data. A mathematical uniqueness argument using those quantities is not automatically a state-only recovery algorithm.

Do not claim:
- finite-observation recovery;
- a computable way to obtain the coefficients;
- reachability of a surviving alternative;
- existence or nonexistence of a collision;
- determination on R from a class-level example.

The earlier statement that a state invariant “cannot” exclude a collision remains withdrawn. Conversely, compatibility at class level does not establish that stronger reasoning on actual returns is impossible.

Record one minor scope clarification in the new report: the collision-constraints report’s phrase “every statement is about the blank start” applies to its actual-history specialisations, not its general algebraic lemmas. Leave the old report unchanged.

8. Deliver a bounded verdict

End with a precise verdict, allowing a mixed result:

A. A structural zero-forcing theorem, with its hypotheses and the exact remaining bridge to actual returns.

B. A surviving-change theorem or construction, with its level (i)–(iv), nonvacuity status and limitations.

C. An algebraic reduction only, with the first unsupported implication identified.

D. An obstruction or correction to a proposed paper claim, with the failed step stated exactly.

Do not promote a reformulation or routine polynomial identity into a result about actual blank returns.

Recommend one next proof target only if the analysis supplies a concrete reason to pursue it. It is acceptable to recommend no immediate Lean expansion if the main issue remains structural.

9. Preservation, report and stop

Add only:

/Users/liamwelsh/Claude/turmite-lean/docs/m6_simultaneous_run_constraints_instruction_verbatim.md
/Users/liamwelsh/Claude/turmite-lean/docs/m6_simultaneous_run_constraints_report.md

Keep the main argument concise; put necessary incidence tables and citation details in appendices. Include the definitions, deductions, hypothesis table, verdict and exact open bridge. Keep provenance factual and separate from the mathematics.

Before and after the work, verify preservation of every previously tracked file and all existing archives. Preserve the author’s untracked material. No verifier is needed for this paper-only milestone.

Report failed checks and tool refusals honestly. Distinguish mathematical failures from tooling failures.

Commit only the two authorised new files locally. Do not push, tag or amend.

Stop after the verified hand-back. No Lean implementation, empirical run, further milestone or Addendum 4.
