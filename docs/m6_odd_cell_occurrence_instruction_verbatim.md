# Commission — bounded paper-only milestone: (OC), whether an odd cell ever lies off the current origin curve of the actual blank history (recorded verbatim)

Received 2026-11-16 22:49:49 GMT (the session transcript's stamp on the author's message: 22:49:49.194Z). The message consisted of the author's typed words `upgrade to macOS 27.2.1 complete;` followed by one pasted block; the pasted block is the commission and is reproduced below the rule; the typed words are not part of it. Recorded 2026-11-16 22:52:57 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before any report, Lean source or evidence file was opened for this milestone and before any text of the milestone was written. After the message and before this record the orchestrating session read parts of its own memory notes (the section on the previous milestone, the protocol paragraph and the section headings), restored its scratch area from the durable copy made before the operating-system upgrade (the restart had emptied it), and looked at its own scratch material of the previous milestone (clock log, extraction script, check script, baseline lists, record header), for the procedure and the format; it holds the previous milestone's results in its session context (as a summary: the session had been compacted before the message) and had, in its reasoning only, noted that the stage-0 statement follows from blankness, as the commission itself says, and otherwise not begun to reason about the mathematics of the question. Its clock (`date -u`): at 22:50:10 its first reading, in its first command after the message, which found the harness working directory moved to the protected `Turmites` tree at the start of the turn (every command of the session since the message begins with a `cd` into this repository and names other locations by absolute path; none of them ran in that tree, read from it or wrote to it) and the scratch area empty; at 22:50:41 the scratch area was restored (3,056 files); at 22:50:59 (its reading at the start of that command) the commission was extracted by script from the session transcript's record of the message into a scratch file (225 lines, 10,677 bytes, sha256 `18fba4b5d7f7c4a3fecedb7e5f41ebe992ff18786f85e409fee0ef639c1f4a61`; one pasted block, no code fence, the 33 typed characters outside it); at 22:51:07 its preflight read HEAD `6f9054742ac5d8f49435254a184cba13f57fd6ad` on `lean/m6-all-odd-residual-occurrence-2026-11-15` (equal to the reviewed baseline named in the commission), repository root `/Users/liamwelsh/Claude/turmite-lean` and an unfiltered working tree of 17 untracked entries (the author's; 1,514 files) with no tracked change and nothing staged, 4,914 tracked files, 76 local branches, 4 tags and no upstream, the two paths to be added being absent; between 22:51:46 and 22:51:51 the baseline was hashed (the 4,914 tracked files, a list differing from the one taken before the previous milestone in exactly the three paths of commit `6f905474`; the 87 tracked archive directories under `docs`, 4,339 files, and the author's 1,514 untracked files, both lists identical to those taken before the previous milestone); at 22:52:08 (the reflog's time; its own reading just after the command: 22:52:13) the branch `lean/m6-odd-cell-occurrence-2026-11-16` was created from that baseline, alone in its command, after a check that no branch of that name existed, and the two paths to be added were then still absent. Everything below the rule is the commission exactly as pasted.

---

Begin a bounded paper-only milestone: investigate (OC), whether an odd cell ever lies off the current origin curve of the actual blank history.

Repository:
/Users/liamwelsh/Claude/turmite-lean

Reviewed baseline:
6f9054742ac5d8f49435254a184cba13f57fd6ad

The objective is to prove or refute OC by symbolic reasoning about the actual blank history, or identify a precise obstruction to doing so. Another reformulation or general conditional criterion alone is not the objective.

1. Protocol and scope

Confirm the repository root, HEAD and unfiltered working tree. If HEAD differs from the reviewed baseline, identify the discrepancy before substantive work; do not reset or discard anything.

Create a dedicated local branch. Record this commission verbatim with a clock reading before substantive work.

Preserve the author’s untracked material and every existing tracked file, including frozen M6 documents, plans, tools, outputs, transcripts, Lean sources, scripts, reports, records and archives.

Keep these reference trees untouched:
/Users/liamwelsh/Claude/vant-hunts
/Users/liamwelsh/Claude/Turmites

Add only:
/Users/liamwelsh/Claude/turmite-lean/docs/m6_odd_cell_occurrence_instruction_verbatim.md
/Users/liamwelsh/Claude/turmite-lean/docs/m6_odd_cell_occurrence_report.md

Do not push, tag, amend, change GitHub’s default branch or modify existing branches.

Reading existing sources and reports, symbolic proofs under quantified hypotheses, and universally quantified finite case analysis are authorised.

Do not compile Lean, run a verifier or solver, enumerate candidates, evaluate a selected trajectory or return, hand-trace the walk, evaluate chosen configurations or label assignments, run Golly, perform empirical runs, extract code or begin Addendum 4.

Do not use recalled or mentally stepped early laps as evidence. Universal case analysis over the finite symbol or tile types is permitted; evaluating a particular blank-history instance is not.

Respect tool refusals. Do not route a refused action through another tool, filename or agent.

2. State the exact question

Use the original blank start throughout:

σ_k := lapIter k blank
V_k := visitedIter k blank emptyVisited
λ_k := historyParity blank blank_blockAligned k
Γ_k := the origin component of tiling σ_k.

State OC exactly:

There exist k : Nat and w : Cell such that
  parity (σ_k w) = 1
and
  ¬ GammaCell σ_k w.

Here GammaCell means that at least one half-edge at w belongs to Γ_k. Being off one particular origin-curve arc is insufficient: the whole cell must be off Γ_k.

The index k is arbitrary. Do not impose oddness on k. “Odd cell” means symbol 1 or 3.

State the exact negation:

For every k and w, parity (σ_k w) = 1 implies GammaCell σ_k w.

Call this global statement ¬OC, and use P_k for its assertion at one stage k.

Keep OC distinct from:
- an all-odd component;
- an anchor-free residual component;
- occurrence at an odd return;
- a surviving certified change;
- two actual returns with equal permitted data;
- determination on R.

3. Verify the existing reduction before extending it

Read the relevant parts of:

- docs/m6_all_odd_residual_occurrence_report.md, especially O1, O3, O5, O10 and Appendices A.2, A.4, A.9 and A.10;
- docs/m6_residual_run_dynamics_report.md, especially the formation and confinement arguments;
- Lap, Propagation, Companions, Returns, History and Transport;
- ContactIndex, ContactPersistence and ContactParity;
- the H1 and actual-return correspondence results;
- CornerCells, BlankReturnCorners and CornerAvoidance where used.

Check every load-bearing assumption against the source.

Re-check O10’s equivalence OC ↔ DG, where DG is a detaching graze:

There exist a lap m and a cell w passed exactly once by Γ_m, with parity (σ_m w) = 0, such that its old Γ_m arc is not on Γ_{m+1}.

Make the half-edge formulation exact. Explain why the unchanged tile at the grazed cell identifies its old arc, and why the other arc cannot put the cell on Γ_{m+1}, using the label update.

In the reverse direction, justify the last lap that visits the odd cell, the single unexchanged pass, and the two cases m + 1 < k and m + 1 = k.

Treat this equivalence as an existing paper result to be checked, not as the new achievement.

4. Analyse the first possible failure

If OC holds, take its least stage k. Derive the appropriate first-failure description rather than assuming it.

In particular, investigate and prove the reduction that:
- k > 0;
- P_j holds for every j < k;
- a witnessing odd cell is produced by a detaching graze in lap k − 1.

If the last-contact argument gives an earlier detachment, explain how minimality rules it out.

Then analyse the transition from σ_{k−1} to σ_k under these actual-history hypotheses.

Track separately:
- odd cells already present before the lap;
- even cells passed once;
- cells passed twice;
- untouched cells;
- the exchanged set;
- the origin curve and every attached companion involved in reconnection.

Identify exactly which cells can become witnesses to the first failure.

Do not assume a single exchange site, a simple detached loop, or an unchanged component through a tile exchange. Account for all reconnections required by the argument.

The central issue is whether the actual lap can leave an unexchanged, singly passed arc in a component other than the new origin component. A local label calculation alone does not settle that global connectivity question.

5. Seek a decisive actual-history argument

Investigate both directions.

A. Exclusion

Can P_k be proved for every actual blank return?

P_0 may be established directly from blankness, without evaluating a lap. Any induction must derive the successor statement from hypotheses already established along the actual blank history.

If a stronger invariant is needed:
- state it exactly;
- prove its initial case and preservation;
- identify how it prevents detachment;
- distinguish any certificate-level part from genuinely dynamical content.

Do not assume that all newly formed components containing updated origin-labelled arcs are the new origin component. Equal labels do not imply equal components.

Do not present “P_k implies P_{k+1} at every reachable stage” without proof as a smaller solved problem; together with the initial case it is the exclusion route itself.

B. Existence

Can actual-history theorems force a detaching graze?

An existence proof need not compute its index. A symbolic existential or contradiction proof is acceptable, provided it concerns the actual blank history.

A local surgery construction or a certified configuration demonstrates occurrence only if its hypotheses are shown to arise from blank.

Do not infer occurrence from:
- a possible reconnection pattern;
- a lack of a known obstruction;
- a conditional two-lap construction;
- the presence of a non-origin component alone;
- an empirical claim or an unexamined saved count.

If only a general preservation claim fails outside the actual blank trajectory, report that limited result and identify the missing reachability bridge.

6. Use consequences of ¬OC with their exact scope

The reviewed report derives, under ¬OC, that an unexchanged single pass is followed by an exchanging single pass through the same arc.

It also derives that every corner of the visited set at an even return has symbol 2 and was visited at two consecutive laps.

Re-check these deductions before relying on them. Preserve the corrected exclusion of a double first pass at a corner: it would put all four neighbouring cells in the visited set.

Seek a contradiction only with an independently established theorem. The existing corner bounds allow one or two visits; that permission is not itself a contradiction.

Do not:
- delete corners and treat the remainder as an authentic visited set;
- transfer corner bounds to arbitrary component boundaries;
- assume an eventual contact or eventual eligibility without proof;
- assume a component never re-forms after it ends;
- infer formation times or labels from permitted current data without proof;
- use transducer correctness or equal residual answers to settle the question.

Any use of end(K), a terminal phase or persistence must retain the reviewed lifetime bounds. State claims about the ending lap conditionally when the end is finite.

7. Required verdict and mathematical consequences

Give one of:

A. OC PROVED ON PAPER:
A symbolic proof of an actual stage and odd cell off its origin curve, with the full actual-history bridge.

B. ¬OC PROVED ON PAPER:
A universal exclusion covering every stage and cell of the blank history.

C. PARTIAL:
A new actual-history restriction or construction step, with the exact first unsupported implication and its quantifiers.

D. NO ADVANCE ON OC:
The existing deductions do not decide it. Identify the failed routes and the precise obstruction without promoting failure to prove into impossibility.

For each result identify the uses of blankness, certificates, H1, reflection, finiteness and return-index parity.

If OC is proved, do not claim that the all-odd residual-component target follows.

If ¬OC is proved, derive exclusion of that target, but do not claim determination on R unless a separate complete argument establishes it.

If the outcome is partial, explain whether the remaining statement is weaker than OC, equivalent to it or stronger. Do not merely rename OC or retreat to another occurrence question without explaining what concrete progress the reduction supplies.

Recommend at most one next task. Recommend Lean formalisation only for a definite new theorem whose proof would secure useful mathematical content. Do not start it.

8. Deliverables, verification and stop

Keep the main argument focused. Put necessary detailed proofs and a hypothesis table in appendices. Keep routine provenance brief.

Use clear labels:
- existing kernel-checked result;
- existing paper result;
- new paper deduction;
- conditional statement;
- open implication.

Record actual failures, refusals and material scope deviations accurately. Distinguish independently reproduced checks from evidence merely read.

Use file and text checks only to verify:
- exactly the two authorised files were added;
- every previously tracked file, archive and item of author material is unchanged;
- quotations and load-bearing citations match their sources;
- the report’s conclusions have exactly the hypotheses their proofs use.

Commit the two explicit paths locally, without pushing, tagging or amending.

Stop after the verified hand-back. No Lean implementation, empirical run, further milestone or Addendum 4.
