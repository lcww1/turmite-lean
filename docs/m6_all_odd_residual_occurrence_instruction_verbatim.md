# Commission — bounded paper-only milestone: two review clarifications, then whether an odd blank return contains an all-odd, corner-free residual component (recorded verbatim)

Received 2026-11-15 18:37:09 GMT (the session transcript's stamp on the author's pasted message: 18:37:09.929Z). Recorded 2026-11-15 18:42:36 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before any report, Lean source or evidence file was opened for this milestone and before any text of the milestone was written. After the paste and before this record the orchestrating session looked only at its own scratch material of earlier milestones (clock log, record header, baseline lists and review tools), for the format; it holds the previous milestone's results in its session context and had, in its reasoning only, begun to consider how the target relates to them and how to organise the work. Its clock (`date -u`): at 18:39:34 its first reading, taken in the command of its preflight, which read HEAD `a9457f924f4f0f4f6ee224b4ef2b7b152ef501c6` on `lean/m6-residual-run-dynamics-2026-11-15` (equal to the reviewed baseline named in the commission), repository root `/Users/liamwelsh/Claude/turmite-lean` and an unfiltered working tree of 17 untracked entries (the author's; 1,514 files) with no tracked change and nothing staged; at 18:40:16 (its reading at the start of that command) the commission was extracted by script from the session transcript's record of the pasted message into a scratch file (204 lines, 11,483 bytes, sha256 `f52965594e46c6c43c8cc7035d0fff21a7dbc3411084bb558708dfa6dcbda6d4`; the pasted text was the whole of the message, with no code fence and nothing outside it), and its first five and last four lines were read against the message; between 18:41:03 and 18:41:09 the baseline was hashed (4,912 tracked files, 75 local branches, 4 tags, no branch matching `lean/m6-all-odd*`; the 87 tracked archive directories under `docs`; the author's 1,514 untracked files, a list identical to the one taken before the previous milestone), and the archive list was then regenerated without seven git-ignored `.DS_Store` files dated October 2026 that the first pass had included and the earlier lists had not (4,339 files, identical to the list taken before the previous milestone); at 18:41:55 (the reflog's time; its own reading just after the command: 18:42:04) the branch `lean/m6-all-odd-residual-occurrence-2026-11-15` was created from that baseline, alone in its command, and the two paths to be added that the commission names were then absent. Everything below the rule is the commission exactly as pasted.

---

Begin a bounded paper-only milestone: append two review clarifications, then investigate whether an odd blank return contains an all-odd, corner-free residual component.

Repository:
/Users/liamwelsh/Claude/turmite-lean

Reviewed baseline:
a9457f924f4f0f4f6ee224b4ef2b7b152ef501c6

The objective is an actual-history existence or exclusion result, or a precise account of the first missing implication. Another conditional criterion for an arbitrary certified configuration is not the objective.

1. Protocol and preservation

Confirm the repository root, HEAD and unfiltered working tree. If HEAD differs from the reviewed baseline, report the discrepancy before substantive work.

Create a dedicated local branch and record this commission verbatim with a clock reading before substantive work. Preserve the author’s untracked material. Target Git operations explicitly at the repository.

Preserve all frozen M6 files, Lean sources, definitions, theorem statements, scripts, records, evidence and archives.

Keep these reference trees untouched:
/Users/liamwelsh/Claude/vant-hunts
/Users/liamwelsh/Claude/Turmites

Authorised changes are exactly:

APPEND ONLY:
docs/m6_residual_run_dynamics_report.md

ADD:
docs/m6_all_odd_residual_occurrence_instruction_verbatim.md
docs/m6_all_odd_residual_occurrence_report.md

Do not push, tag or amend.

This is paper-only. Reading existing sources and reports, symbolic proofs under quantified hypotheses, and universally quantified finite case analysis are authorised.

Do not compile Lean, run a verifier or solver, enumerate candidates, evaluate a concrete trajectory or return, hand-trace the walk, evaluate selected configurations or label assignments, run Golly, perform empirical runs, extract code or begin Addendum 4.

An existence proof must come from symbolic deductions about the actual blank history. Selecting a return and calculating its trajectory is outside scope, including mental hand-tracing. Proofs using arbitrary indices, minimality and induction are allowed; keep their hypotheses explicit.

Respect tool refusals. Do not route a refused action through another tool, filename or agent.

2. Append the two clarifications first

Append a dated, labelled review clarification to the residual-run-dynamics report. Preserve every existing byte.

(a) Scope of zero forcing

Quote and qualify the passage presently at lines 274–276 saying that the run constraints bear on determination “only through (ZF)”.

State that universal zero forcing over class C is the sufficient route analysed by the current relaxation. It is not the only possible use of the run constraints: additional restrictions on differences between actual returns could combine with those equations to establish determination even when nonzero certified survivors exist.

Do not claim such an additional restriction has been proved.

(b) Finite indexing of transport

Clarify that the sums in Theorem I and its graze form range over the nonempty maximal old runs contained in the later run, equivalently the nonempty maximal consecutive blocks used in Appendix 2.

The Lean predicates MaximalColumnRun and MaximalRowRun permit length zero. An unrestricted interpretation of empty-set containment is not the intended finite indexing.

Handle an empty later run separately: both counts and the empty sum are zero. This makes the statement match the existing block proof; it introduces no new mathematical assumption about the walk.

Do not rewrite the original passages, modify an archive, or add unrelated corrections.

3. State the exact occurrence question

Use the original blank start throughout:

σ_r := lapIter r blank
V_r := visitedIter r blank emptyVisited
λ_r := historyParity blank blank_blockAligned r.

The target is whether there exist an odd return index r and a half-edge p whose component K in tiling σ_r satisfies all of:

- StageAnchorFree σ_r V_r p, with every clause of the repository definition retained;
- K avoids the mirror line;
- K lies in the upper half-plane;
- every cell w of K has parity (σ_r w) = 1;
- no cell of K is an IsCornerCell of the actual visited set V_r.

Use the repository’s definition of a corner, including every allowed orientation. Do not substitute corners of a bounding box, of K itself, or of a modified visited set.

“All odd” means symbol parity 1; it does not require every symbol to be 1. Symbols equal to 3 are allowed.

If upper-half-plane membership is expressed using one representative and line avoidance, derive the statement for the entire component using the reviewed separation theorem.

Write both the existential statement and its exact negation. Keep this target distinct from:

- existence of any anchor-free component;
- existence of a primordial anchor-free component;
- existence at an even return;
- existence of a certified alternative;
- existence of two actual returns with equal permitted data.

4. Verify the reduction from occurrence to a surviving change

Read the relevant sources and the residual-run-dynamics report, including the new clarification. Check the short consequence of the target before pursuing its occurrence.

For any component satisfying the target, derive:

- it has exactly one arc at each of its cells, using the certificate cell equation and oddness;
- its mirror is distinct and lies in the opposite half-plane;
- its paired change is nonzero, admissible, reflection-invariant and zero on line-meeting components;
- it satisfies every maximal row and column run equation;
- it satisfies the additional even half-column equations, with the boundary conditions explicit;
- it satisfies the corner condition because its support avoids the actual visited-set corners.

Use the reviewed balance identities with their cross-consistency and arc-constancy hypotheses. Do not assume intermediate-stage admissibility.

Identify which of these are already proved in Lean, which follow from earlier paper results, and which are deductions made here.

An occurrence would refute universal zero forcing by these three constraint families at that return. It would not establish a collision, refute OddBlankReturnDataInjective, or prove that every further necessary collision condition is satisfied.

5. Investigate actual occurrence or exclusion

Read the relevant parts of:

- ContactIndex, ContactPersistence and ContactParity;
- the lap-update, certificate-propagation and visitedness results;
- the formation and transport arguments in the residual-run-dynamics report;
- ComponentToggle, SymmetricPair and ReflectionReturns;
- the corner and frontier-history results.

Check assumptions against the sources.

Investigate both possibilities without assuming either:

A. Actual occurrence is forced or can be proved to occur.

B. The full target is impossible at every odd blank return.

Use the formation law to organise the analysis, while retaining the distinction between formation, last contact and first residual eligibility.

In particular:

- Analyse the primordial route separately from components re-formed by a lap.
- Do not treat absence of primordial components as exclusion of the full target.
- For a re-formed component, account for every exchanged cell and every subsequent contact needed to make all its cells odd.
- The two-lap proposition is a conditional transition theorem. Establish its hypotheses from actual-history results before using it as an occurrence argument.
- Derive all three moving anchor exclusions at the proposed return. A visited, all-odd component off the current origin curve is not automatically StageAnchorFree.
- Establish oddness of the return index. Do not move an even-return configuration to an odd return without proving persistence, all-oddness, corner avoidance and the full anchor condition there.
- Do not silently assign label zero to the component. Primordial components have that historical label, but the full target includes re-formed components.
- Where a corner argument depends on the component’s label, state that dependence explicitly.

A structural construction must show that the actual walk from blank produces the required situation. A local surgery picture, an abstract incidence system, a certified field, or an admissible changed field does not supply that bridge.

A universal exclusion must address the complete target, including re-formed components and both possible labels. If only a subclass is excluded, report exactly that.

6. Guard against circularity and overstatement

Do not:

- infer formation time or last-contact parity from permitted current data without proof;
- assume a fixed component persists through an exchange;
- assume that all last-exchanged cells are eventually grazed before eligibility;
- assume finite waiting guarantees eligibility or contact;
- infer occurrence from the absence of a known obstruction;
- infer impossibility because a conditional construction has no known instance;
- delete visited-set corners and treat the remainder as an authentic visited set;
- use equal residual answers or transducer correctness to prove determination;
- replace an actual-history condition by the coefficient pattern the argument needs;
- present the frontier comparison (U), or an equivalent injectivity statement, as a smaller missing lemma.

If the analysis stops, state the first unsupported implication with its quantifiers and dependencies. Explain whether it is weaker than the occurrence target, equivalent to it, or stronger. Do not merely rename the target.

7. Required verdict

Give one of these, allowing a mixed result where the scopes are explicit:

A. EXISTENCE PROVED ON PAPER:
A symbolic proof that some actual odd blank return satisfies the full target.

B. EXCLUSION PROVED ON PAPER:
A symbolic proof that no actual odd blank return satisfies the full target.

C. PARTIAL:
A new actual-history restriction, subclass exclusion, or construction step, with the exact remaining bridge and its relationship to the target.

D. NO ADVANCE ON OCCURRENCE:
The existing deductions were insufficient. Identify the precise failed routes and unsupported steps without promoting them to impossibility claims.

For every result state whether oddness, blankness, reflection, finiteness and full anchor-freeness are used.

If A holds, explain exactly which zero-forcing strategy it defeats and why determination remains open.

If B holds, explain why excluding this survivor family does not exclude changes supported on several components or establish determination.

Recommend at most one next mathematical task. Recommend Lean formalisation only if there is a definite new theorem worth securing; do not start it.

8. Report, verification and stop

Keep the main report concise. Put necessary detailed proofs and a hypothesis table in appendices. Keep routine provenance brief.

Record failures, refusals and scope deviations accurately, separately by party if delegation is used. Distinguish checks independently reproduced from logs merely read.

Use file and text checks only to verify:

- the old residual-run-dynamics report is an exact byte prefix of the appended file;
- only the three authorised paths changed;
- every other previously tracked file, archive and item of author material is unchanged;
- quotations and load-bearing citations match the sources.

Commit the three explicit paths locally. Do not push, tag or amend.

Stop after the verified hand-back. No compiler, verifier, empirical run, further milestone or Addendum 4.
