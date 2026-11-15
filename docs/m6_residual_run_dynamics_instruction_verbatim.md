# Commission — bounded paper-only milestone: actual-history dynamics of residual components and their run constraints (recorded verbatim)

Received 2026-11-15 14:25:53 GMT (the session transcript's stamp on the author's pasted message: 14:25:53.436Z). Recorded 2026-11-15 14:29:19 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before any report, Lean source or evidence file was read for this milestone (only the orchestrating session's own protocol notes, clock logs and review tools of earlier milestones were looked at, for the format) and before any text of the milestone was written. Its clock (`date -u`): at 14:26:28 its first reading, taken in the command of its preflight, which read HEAD `53976bd9314fd4e595e537f476d365a789edea02` on `lean/m6-simultaneous-run-constraints-corrections-2026-11-15` (equal to the reviewed baseline named in the commission), repository root `/Users/liamwelsh/Claude/turmite-lean` and an unfiltered working tree of 17 untracked entries (the author's) with no tracked change and nothing staged, 4,910 tracked files, 74 local branches, 4 tags and no branch matching `lean/m6-residual*`; at 14:26:47 (its reading at the start of that command) the commission was extracted by script from the session transcript's record of the pasted message into a scratch file (199 lines, 11,473 bytes, sha256 `e0047568b892812dc0f039383b0109b9f300aed99eae41599883fccbb9048505`; the pasted text was the whole of the message, with no code fence and nothing outside it), and its first five and last four lines were read against the message; between 14:28:13 and 14:28:19 the baseline was hashed (4,910 tracked files; the 87 tracked archive directories under `docs` with 4,339 files; the author's 1,514 untracked files — the last two lists identical to those taken before the previous milestone); at 14:28:31 (the reflog's time; its own reading just after the command: 14:28:39) the branch `lean/m6-residual-run-dynamics-2026-11-15` was created from that baseline, alone in its command, and the two paths named in the commission's item 9 were then absent. Everything below the rule is the commission exactly as pasted.

---

Begin a bounded paper-only milestone: investigate the actual-history dynamics of residual components and their run constraints.

Work in:
/Users/liamwelsh/Claude/turmite-lean

Reviewed baseline:
53976bd9314fd4e595e537f476d365a789edea02

The objective is to obtain a structural statement about the blank history that advances the determination problem, or to identify precisely why the current run-constraint strategy cannot supply one. Another general conditional quadratic-system criterion is not the objective.

1. Protocol and scope

Confirm the repository root, HEAD and unfiltered working tree. Preserve the author’s untracked material. Create a dedicated local branch and record this commission verbatim with a clock reading before substantive work.

Target Git operations explicitly at the repository. Do not push, tag or amend.

Preserve all frozen M6 files, every existing Lean definition and theorem, scripts, reports, records, evidence and scratch-proof archives.

Keep these reference trees untouched:
/Users/liamwelsh/Claude/vant-hunts
/Users/liamwelsh/Claude/Turmites

Reading existing sources and reports is authorised. Symbolic algebra, proofs for quantified configurations and universally quantified finite case analysis are authorised.

Do not compile Lean, run a verifier or solver, enumerate candidates, evaluate a concrete blank trajectory or return, hand-trace the walk, evaluate chosen assignments in a particular example, run Golly, perform an empirical run, extract code or begin Addendum 4.

Distinguish symbolic reasoning under hypotheses from evaluating a selected configuration. Do not use numerical examples as evidence.

Respect tool refusals. Do not route refused actions through another tool or filename.

2. Read the relevant foundations and avoid repeating failed routes

Read the corrected simultaneous-run-constraints report, including its appended corrections, and the relevant parts of:

- the collision-constraints report;
- the frontier-history report;
- the collision paper report;
- ContactIndex, ContactPersistence and ContactParity;
- ComponentToggle, AdmissibleChange and ReflectionReturns;
- ChangeSymbols, ChangeLabelBalance, ChangeParityCount and CollisionRunConstraints;
- the lap-update, visitedness and confinement results needed below.

Use the exact repository definitions and cite their assumptions.

Carry forward these conventions:

- mixed quadratic terms are summed over unordered pairs;
- edge-word identities require arc constancy and cross-consistency;
- a fixed class has zero change value, not necessarily zero base label;
- both members of a mirror pair map to the same orbit variable.

The earlier comparison of two last-contact values ended at an implication equivalent to the original determination problem. Do not reproduce that comparison and call it a new invariant.

This investigation concerns what one actual history can produce, and how its run constraints evolve.

3. Fix the objects and distinguish three events

For the original blank start, write:

σ_k := lapIter k blank
V_k := visitedIter k blank emptyVisited
λ_k := historyParity blank blank_blockAligned k.

At a return r, fix a component K of tiling σ_r that is anchor-free and avoids the mirror line. Its reflected partner is distinct. Let δ_K be the reviewed paired change.

Keep separate:

(a) a geometric component being created or re-formed by a lap;
(b) a fixed component’s last contact with the origin curve;
(c) a component first becoming eligible as an anchor-free residual component.

These need not occur at the same lap. Eligibility also depends on the moving current, next and companion anchors.

Use the reviewed LastContact definition for the fixed endpoint component. Do not assume it existed unchanged before the interval on which the persistence theorem actually applies.

State whether each argument needs odd r. Do not impose oddness on intermediate contact indices.

4. First target: exact transport of run constraints during persistence

Derive a precise paper theorem for a component, or a finite reflection-compatible family of components, that remains geometrically unchanged over a contact-free interval.

From the reviewed update and persistence results, establish exactly:

- which component cells retain their symbols;
- which labels and change values remain fixed;
- when every cell supporting the change is already visited;
- how V_k may still grow outside those cells.

Then analyse the run constraints under that growth.

An old maximal row or column run may become part of a larger run. Several old runs may merge, and a column run may become self-mirror. Therefore do not assume that the equation list, its indexing or its strength remains unchanged.

Seek an exact formula expressing each later run’s q-value as the sum of the relevant earlier contributions, accounting for newly visited cells.

Prove the geometric containment and partition facts used in that formula. Explain why new cells contribute zero, if that is claimed, from the support of the change—not from an assumed equality of whole fields.

Determine the direction of each consequence:

- Does satisfaction of every earlier run equation imply satisfaction of every later one?
- Does the converse hold?
- Can earlier nonzero contributions cancel when runs merge?
- What happens when an upper run joins its reflected partner?

Do not promote a one-way preservation result to invariance.

Keep eligibility in A, B or C separate from the algebraic transport of q. If admissibility at an intermediate stage is not established, use only the weaker hypotheses actually proved there.

This transport theorem is preparation. Its contribution to the determination question must be assessed in the later items.

5. Main target: determine what actual lap transitions impose

Analyse the transition at the last contact, or at the first eligible stage, using the actual lap update—not an arbitrary certified alternative.

For a fixed final component, identify the pre-transition arcs and components from which it is assembled. Account for all reconnections needed by the argument. Do not assume a simple “pinched-off loop” picture or that only one exchange site is involved.

Use the local contact formula and certificate propagation to derive the resulting run contributions or linear coefficients for its paired change.

The key questions are:

- Does actual formation force a nonzero run constraint somewhere?
- Does it instead force a family of paired changes to satisfy every run constraint?
- Can either conclusion be transported to a later anchor-free stage by item 4?
- If neither follows, what precise local or chronological datum remains uncontrolled?

The unverified detached-loop scenario mentioned in the earlier hand-back is only a conjectural idea. Do not adopt it as a fact or test it by tracing a concrete trajectory.

Prefer a theorem applying to a quantified class of actual transitions over another statement conditional on the desired coefficient pattern.

A claim such as “if all coefficients vanish, the pair survives” is already known. It is not a new dynamical result.

6. Test the connection to determination honestly

For any proposed zero-forcing result, identify exactly what the blank-history theorems supply. Do not assume an elimination order, unequal outer labels, a private run or a rank condition merely because it would finish the argument.

For any proposed survivor:

- prove nonzero change, admissibility, reflection invariance and line vanishing;
- prove satisfaction of every relevant row and column run equation;
- distinguish a theorem conditional on a component’s existence from a proof that such a component occurs at an actual return;
- distinguish a certified alternative at an actual return from a second actual return.

If an existence hypothesis remains unproved, state that immediately.

The report also records additional necessary even-half-column equations beyond Z_r. If a survivor is obtained, say explicitly whether it satisfies those equations, violates one, or has not been analysed against them. Do not call a Z_r survivor compatible with every known collision constraint without that check.

A nonzero class-C survivor at an actual return would refute the proposed universal zero-forcing property at that return. It would not by itself refute OddBlankReturnDataInjective.

Conversely, proving determination does not require ruling out every certified alternative. Keep that stronger sufficient target distinct from the actual-collision target.

7. Guard against known circularities

Do not:

- assume a fixed component survives a contact;
- infer a last-contact index or its parity from the current data without a proof;
- equate historical values merely because the endpoint records agree;
- delete visited-set corners and treat the remainder as an authentic visited set;
- transfer corner bounds to an arbitrary interior component boundary;
- use correctness of the transducer to assume equal residual answers;
- interpret unavailable direct inputs as quantities that cannot possibly be inferred on R.

The earlier corner and frontier results may be used with their exact hypotheses. If they add a restriction to the present component-dynamics argument, exhibit the new deduction explicitly.

Keep all return times and indices attached to the original blank start. No implicit restart at a current field.

8. Required outcome

Give one of the following, allowing a mixed verdict:

A. A new actual-history restriction that supplies a genuinely usable part of zero forcing.

B. A surviving-change theorem with its exact dynamical hypotheses, together with a clear statement of whether occurrence at an actual return has been proved.

C. An exact transport or formation law, with the first remaining unsupported implication identified and an explanation of whether it is weaker than the determination problem.

D. A demonstrated limitation of this route, distinguishing what has been ruled out from what remains possible.

Do not present a reformulation of injectivity, a conditional coefficient criterion already in the report, or an abstract incidence example as progress at actual returns.

If a result merits Lean formalisation, recommend one exact theorem and explain what new mathematical content its proof would secure. Otherwise recommend stopping this route or identify one specific missing lemma. Do not launch the next task.

9. Deliverables and preservation

Add only:

/Users/liamwelsh/Claude/turmite-lean/docs/m6_residual_run_dynamics_instruction_verbatim.md
/Users/liamwelsh/Claude/turmite-lean/docs/m6_residual_run_dynamics_report.md

Leave existing reports unchanged. Record any necessary clarification in the new report, including that the earlier concrete-assignment checks were not authorised by their commission.

Keep the main argument concise. Use appendices for necessary derivations and a hypothesis table; keep routine provenance brief.

Before and after the work, verify preservation of every previously tracked file, all existing archives and the author’s untracked material. Use file and text checks only.

Report actual failures, refusals and limitations accurately. Distinguish independently reproduced checks from evidence merely read.

Commit only the two authorised new files locally, without pushing, tagging or amending.

Stop after the verified hand-back. No Lean implementation, empirical run, further milestone or Addendum 4.
