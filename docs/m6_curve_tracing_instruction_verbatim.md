# Commission — bounded milestone: effective frozen-curve tracing and first-lap construction from finite symbol data, producing the two origin-curve domains needed by C2 (recorded verbatim)

Received 2026-11-08 (the orchestrating session's clock: about 12:55 GMT; its first preflight command ran at 12:57:22 GMT and read HEAD `7e1d0510a6e760724b2ce142e9537fd5474dcee4` on `lean/m6-blank-replay-2026-11-08`, repository root `/Users/liamwelsh/Claude/turmite-lean`, with 17 porcelain lines, all untracked (1,514 entries with `--untracked-files=all`), 4,540 tracked files and 56 local branches; it saved the commission file at 12:58:51 GMT and hashed the 51-archive baseline, 373 files, and the 4,540 tracked files at 12:59:21 GMT); recorded 2026-11-08 13:23:27 GMT, before any other work of the milestone, with branch `lean/m6-curve-tracing-2026-11-08` checked out at commit 7e1d0510a6e760724b2ce142e9537fd5474dcee4. The milestone's agent confirmed that commit as HEAD on branch `lean/m6-curve-tracing-2026-11-08`, with repository root `/Users/liamwelsh/Claude/turmite-lean` (`git -C /Users/liamwelsh/Claude/turmite-lean rev-parse --show-toplevel`), at 2026-11-08 13:22:36 GMT (the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; 1,514 entries with `--untracked-files=all`; 4,540 tracked files; none of `docs/m6_curve_tracing_instruction_verbatim.md`, `docs/m6_curve_tracing_report.md` and `docs/m6_curve_tracing_evidence` existed, checked by the agent's next command at 13:22:42 GMT). The commission's dedicated branch was created by the orchestrating session, not by the milestone's agent: it created `lean/m6-curve-tracing-2026-11-08` from that commit (the HEAD of `lean/m6-blank-replay-2026-11-08`) at 2026-11-08 13:06:56 GMT with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c lean/m6-curve-tracing-2026-11-08`, after checking `rev-parse --show-toplevel`, HEAD and the absence of modified tracked files in the same command, because the permission classifier refuses agents' branch commands; the milestone's agent ran no branch command. This agent never read, listed, wrote or ran anything in either protected tree (`/Users/liamwelsh/Claude/vant-hunts`, `/Users/liamwelsh/Claude/Turmites`). The record was written in the milestone's scratch directory at 13:23:27 GMT and placed in the repository with one `cp`. The commission text below is appended by `cat` from the file supplied by the orchestrating session (77 lines, sha256 5fcc7a05e421135c05273915a0f0f99a54953f65f3c830674f96ca5085f2f1ec), not retyped.

---

Begin a bounded Lean milestone: effective frozen-curve tracing and first-lap construction from finite symbol data, producing the two origin-curve domains needed by C2.
Work in `/Users/liamwelsh/Claude/turmite-lean` from reviewed baseline `7e1d0510a6e760724b2ce142e9537fd5474dcee4`.
Confirm HEAD, repository root and the unfiltered working tree. Preserve the author’s untracked material. Create a dedicated branch and record this commission verbatim with the clock time before substantive work. Use explicit absolute repository targeting for Git mutations.
Preserve frozen M6 files, existing definitions and theorem statements, and all evidence archives. Keep both protected reference trees untouched.
Continue the adopted M2 construction within its recorded scope. Define and prove everything symbolically. No trajectory or concrete candidate evaluation, synthetic witness, Golly run, extraction, validation rerun, push or Addendum 4 work is authorised.
The targets below are proposals to prove. Report an obstruction rather than weakening them silently.

1. Provide a finite symbol-data interface.

Use a finite support-cover list and a finite-indexed symbol table, decoded as blank outside the list. Reuse the reviewed finite-table machinery where appropriate.
The list need only cover the nonblank symbols; it need not be the exact support. Prove finite rotor support from the representation rather than accepting it as an operational input.
Provide an adapter from a generated replay snapshot that reads only its finite symbol table. Do not use its time, head, visited flags or crossing-parity table to construct geometry.
Operational inputs may contain the finite symbol data, a public fuel, and an initial half-edge for a generic tracing helper. They must not contain a return index, semantic curve presentation, chosen period, certificate, stored record R, oracle or correctness proof.

2. Trace a frozen curve using only computable geometry.

Inspect the reviewed `ReplayTraversal` and `CurvePeriod` machinery and reuse suitable definitions and lemmas without changing them.
Construct each tile directly from the decoded symbol and the public tile rule. Follow the frozen directed step. The origin wrapper starts at `axisEdge`.
The finite support-cover list is NOT a confinement domain. A curve may leave it; outside it the symbol is known to be blank. Do not import the blank walker replay’s first-exit stopping rule into this tracer.
Closure must mean the first positive return to the initial directed half-edge. Revisiting its cell through the other arc does not close the trace. Record each directed state once; do not record the closing arrival again. Cells may occur twice.
Keep exhaustion explicit and retain the captured partial path. If reusing a result type with a missing-geometry branch, prove that branch impossible for the total finite-data decoder.
Prove step provenance, captured-tile correctness, entry orientation, fuel accounting, closure specifications and stability of a closed result under larger fuel. State the path’s ordering convention precisely.
No operational definition may decide `OnGamma`, `OnCompanion`, `visitCount` or another semantic curve predicate by classical choice. Such notions belong in correctness statements.

3. Prove termination and exact origin-curve outputs.

Derive finiteness of the traced component from the finite symbol representation and the reviewed finite-rotor-support theorem. Derive a minimal positive period inside the proof.
For every finite symbol input, prove existence of sufficient public fuel and eventual stability. No selected adequate period or budget may be consumed by the tracer.
For a closed origin trace, prove:

* Exact correspondence to the first directed period.
* No repeated directed states.
* Complete half-edge coverage, with the required entry/exit conversion.
* Equality of the captured arc collection with the registered origin-curve arcs.
* Equality of the computed cell pass count with `visitCount` on every cell.
* An exact duplicate-free list of the cells passed once.

Do not equate membership in the directed-state list with unrestricted half-edge membership without proving the conversion.

4. Construct the first lap as finite symbol data.

Only after the origin trace closes, compute the updated symbols from its captured pass counts.
Build an explicit finite support cover for the result from the input cover and the traced cells. Prove that decoding the new table equals `lapSymbols` of the decoded input on EVERY cell, including cells outside both lists.
Compute exchange decisions from the known symbols and computed counts, and prove agreement with `Exchanged`. No classical decision of the semantic exchange predicate may enter the computation.
An incomplete trace must not be treated as a complete lap. Propagate its explicit outcome and retain its partial evidence.
The general result is correctness of the frozen-lap transformation for finite symbol data. Do not claim physical one-lap realisation for arbitrary symbol fields without the required hypotheses.

5. Construct the second origin curve from the computed lap.

Run the same tracer on the finite symbol table actually produced by item 4. Do not supply a separate semantic next-stage field.
Provide a pipeline with explicit outcomes for an incomplete first trace, an incomplete second trace and completion. Use a public fuel convention and document it precisely; consume no hidden stage budgets.
On completion, prove that the two captured paths, counts and count-one lists describe Γ(σ) and Γ(lapSymbols σ). Prove existence of sufficient fuel for the whole pipeline and stability thereafter.
Prove extensionality for finite representations decoding to the same symbol field. Compare paths, counts, lists and decoded updated fields; do not require equality of differently indexed tables.
This milestone generates the first two curve domains required by C2. It does not yet enumerate companions or construct Π.

6. Connect the construction to generated candidates.

For a snapshot in the reviewed blank replay’s candidate list, derive its actual odd return index through the existing soundness theorem.
Use the snapshot’s decoded symbol-field equality to prove:

* The first trace describes Γ_j.
* The constructed lap table decodes to the actual stage at j+1.
* The second trace describes Γ_{j+1}.
* Both count-one lists have the exact domains required by C2.

The index remains inside the correctness proof. Use `lapIter_succ'` and the reviewed actual-history bridge for timestamps; do not infer physical realisation for arbitrary finite tables.
No external oracle question or stored-record read is needed. Do not introduce an external-query transcript for this construction.

7. Verify, report and stop.

Use additive modules and only necessary integration edits.
Before any verifier write, protect all 51 existing archives, including `/Users/liamwelsh/Claude/turmite-lean/docs/m6_blank_replay_evidence`. The baseline is 5,276 signatures, 9,311 kernel records and 373 archive files.
Run the established scratch refusal rehearsal, verifier into a genuinely fresh destination, signature and kernel-record inclusion checks, archive preservation checks and scratch root-verifier comparison. Record every attempt accurately.
Audit operational dependencies for semantic decisions, chosen periods and hidden history inputs. Report standard foundational dependencies accurately. Check especially directed closure, paths leaving the support cover, duplicate cells versus duplicate directed states, incomplete-lap propagation, full-field equality after the lap and the j/j+1 timestamps.
Write a concise correspondence report distinguishing computable definitions, arbitrary finite-field correctness, termination, generated-candidate correctness and the remaining gaps.
Commit only authorised paths, without pushing or amending earlier commits.
Stop before companion/fossil enumeration, Π-domain generation, operational C2 filtering, the complete procedure P, achievement (c), any claim about Λ’s cardinality, empirical execution, residual elimination and Addendum 4.
