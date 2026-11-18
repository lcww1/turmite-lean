# Commission — classify the stage-3 detached components against the all-odd, corner-free residual target (recorded verbatim)

Received 2026-11-17 23:20:23 GMT (the session transcript's stamp on the author's message: 23:20:23.415Z). The message consisted of one pasted block, with nothing typed outside it; the pasted block is the commission and is reproduced below the rule. Recorded 2026-11-17 23:24:54 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before any Lean source, report or evidence file was opened for this milestone and before any Lean code or text of the milestone was written. One thing did precede this record and is disclosed here: on first reading the commission the session reasoned, in its head only, from the kernel-checked results of the previous milestone that it holds in its context (the stage-3 field and its tiling), about the components through the twelve witness cells, and formed an expectation about the verdict. That reasoning stays inside this commission's evaluation boundary (stages 0–3), but it came before the record; no source was opened and no command was run for it, and it is not evidence. The session also holds in its context its own inadmissible reasoning step of 21:18 in the previous milestone (what field the lap of the stage-3 field would produce; disclosed in `docs/m6_stage3_oc_witness_report.md`). It will not use that step, will not give it to the subagent, and will treat any clause that would need it as an outstanding obligation, as the commission requires. After the message and before this record the session confirmed that the repository instructions `AGENTS.md` are unchanged since it last read them (99 lines, sha256 `7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66`) and read the header of its own previous record, for the format. Its clock (`date -u`): at 23:22:06 its first reading, in its first command after the message; the harness working directory may have moved to the protected `Turmites` tree at the start of the turn, and every command of the session since the message begins with a `cd` into this repository and names other locations by absolute path (none ran in that tree, read from it or wrote to it); in that command the commission was extracted by script from the session transcript's record of the message into a scratch file (163 lines, 8,646 bytes, sha256 `90d37ae4b1f62a66e09784c52433cf4849603f0eccce5a162fa5bd1720795a20`; one pasted block, nothing outside it). The scratch name it chose was already the name of its scratch copy of an earlier commission, which the extraction overwrote; a guard in its next command exposed this at once, the new file was renamed and the earlier copy was restored from a durable copy (no repository file was involved). At 23:22:18 its preflight read HEAD `84de24eed4c57662c1ec914e8e4a8cb7ed2daaac` on `lean/m6-stage3-oc-witness-2026-11-17` (equal to the expected baseline named in the commission), repository root `/Users/liamwelsh/Claude/turmite-lean` and an unfiltered working tree of 17 untracked entries (the author's; 1,514 files) with no tracked change and nothing staged, 4,952 tracked files, 78 local branches and 4 tags; between 23:23:34 and 23:23:39 the baseline was hashed (the 4,952 tracked files; the 88 tracked directories under `docs`, listed afresh from the repository, 4,370 files, of which the 4,339 lines of the previous list are all present and the 31 new ones are the stage-3 OC evidence; and the author's 1,514 untracked files, a list identical to the one taken before the previous milestone); at 23:23:55 (the reflog's time) the branch `lean/m6-stage3-residual-components-2026-11-17` was created from that baseline, alone in its command, after a check that no branch of that name existed locally or on the remote. Everything below the rule is the commission exactly as pasted.

---

Commission: classify the stage-3 detached components against the all-odd, corner-free residual target.

This is a bounded Lean investigation with a concise mathematical report. Determine whether the confirmed stage-3 OC witnesses yield the stronger residual-component occurrence sought in the earlier reports. Do not assume that an odd cell off the origin curve belongs to an all-odd or anchor-free component.

1. Baseline and preservation

Expected baseline:
84de24eed4c57662c1ec914e8e4a8cb7ed2daaac
lean/m6-stage3-oc-witness-2026-11-17.

Confirm HEAD and the unfiltered working tree. If HEAD differs, identify the difference before implementation; do not reset or discard work.

Create a dedicated branch using the actual date. Record this commission verbatim with a clock reading before proof work.

Preserve every frozen M6 document, plan, tool, run output, transcript and hash list; all existing evidence archives, including the stage-3 OC archive; all existing definitions and theorem statements; and the author’s tracked and untracked work.

Do not modify the reference trees or synced project sources.

Authorised changes: additive Lean modules, necessary integration imports and verifier/statement integration, a fresh evidence directory, the verbatim commission, and a new report:
docs/m6_stage3_residual_components_report.md.

Do not rewrite earlier reports. Explain their superseded OC status in the new report.

2. Exact target

Use the repository definitions:

σ₃ := lapIter 3 blank
V₃ := visitedIter 3 blank emptyVisited
K(p) := the complete component of p in tiling σ₃.

The target at this odd return is the conjunction:

(a) StageAnchorFree σ₃ V₃ p;
(b) ¬ MeetsLine (tiling σ₃) p;
(c) every half-edge q connected to p is AboveLine;
(d) every cell carrying a half-edge of K(p) has parity 1 in σ₃;
(e) no cell of K(p) is an IsCornerCell of V₃.

Read the exact definitions and the occurrence report’s Occ.1–Occ.5. State the target precisely in Lean, using the existing predicates rather than weaker substitutes.

In particular, StageAnchorFree requires every component cell to be:
- visited at stage 3;
- off Γ₃;
- off Γ₄;
- off the companions attached by lap 4.

The last two clauses refer to lapSymbols σ₃. Do not conflate them with exclusion from Γ₃.

3. Evaluation boundary

Reuse the kernel-checked stage-0–3 results. Bounded evaluation and proof-producing normalisation within stages 0–3 remain authorised.

You may:
- inspect the complete frozen stage-3 tiling;
- trace its components;
- derive and inspect V₃;
- check component membership, symbols, visitedness, reflection and corners.

Do not construct or evaluate σ₄, execute lap 3, or investigate any later stage. A frozen traversal of a stage-3 component does not update symbols and is allowed.

Previously proved general theorems may discharge a lookahead clause without evaluating a later stage. If a surviving candidate genuinely requires a new stage-4 calculation, report the exact outstanding obligation and stop at that boundary.

No empirical trajectory run, M6 validation rerun, CPU/GPU experiment, Golly run, benchmark, external solver or unbounded search is authorised.

No sorry, admit, new axioms or native_decide.

4. Classify the complete candidate population

Start from the reviewed theorem stage3_witness_iff: the odd cells off Γ₃ are exactly blankRing.

Consider every stage-3 component incident to any side of any cell in blankRing. Cover both arcs at every witness cell. Deduplicate by proved component equality, not by representative coordinates or visual resemblance.

For each distinct component, establish:
- an explicit representative;
- its complete half-edge and cell sets;
- closure and coverage;
- its relation to the origin component;
- its mirror partner or self-mirror status.

A path prefix is insufficient. Use a complete directed period and the reviewed connectivity results, or another proved finite component certificate. Include entry and exit half-edges as required.

Do not restrict a traced component to blankRing: it may contain core cells or cells outside the previously visited region.

Prove that this finite population covers every possible instance of the stage-3 target. A component satisfying the target contains an odd cell off Γ₃, so the reviewed witness classification must place it in this population.

Distinguish “a component containing an OC witness” from “a component newly formed by lap 2”. Establish the latter description only if needed and proved.

5. Check the stage-3 conditions first

Derive an exact finite presentation of V₃ from the reviewed visitedness update and visit counts. Do not substitute nonzero-symbol support for visitedness.

For every candidate component, check:

- All-oddness: every component cell, not merely its witness cells.
- Visitedness: every component cell lies in V₃.
- Current-curve exclusion: no component cell lies on Γ₃ through either arc.
- Mirror-line avoidance and the upper-half-plane condition.
- Corner-freeness under the exact IsCornerCell definition.

A non-origin component can share a cell with the origin component through the other arc. Component inequality alone does not establish current-curve exclusion.

Corners mean two adjacent unvisited neighbours, in any of the four orientations. They are not merely corners of the bounding box. Do not delete cells, change the visited set or infer corner-freeness from a drawing.

When a condition fails, give an explicit offending cell or half-edge and a kernel-checked failure theorem. For a corner, identify the two adjacent sides and prove both neighbours unvisited.

Prefer the strongest simple conclusion supported by these checks. For example, if every candidate already fails all-oddness, prove that directly; do not undertake unnecessary lookahead work.

6. Residual conditions and verdict

For a component that survives the stage-3 checks, examine the remaining StageAnchorFree clauses using existing general theorems within the evaluation boundary.

Never assume that:
- all-oddness implies anchor-freeness;
- current exclusion implies next-curve or companion exclusion;
- a component persists through an exchange;
- a later re-formation is part of the same persistence interval.

Use one of these verdicts:

A. Full occurrence at stage 3.
Give an explicit representative and prove every target clause, hence the stronger occurrence statement at r = 3.

B. No occurrence at stage 3.
Prove that every representative fails a required clause, and use coverage to obtain a theorem excluding the target for every half-edge p at stage 3. State exactly which conditions do the excluding.

C. Stage-3 classification complete, lookahead unresolved.
Identify the surviving representatives, prove all completed checks, and state the precise remaining next-curve or companion obligation. Do not describe a surviving candidate as a residual occurrence.

Failure at stage 3 does not exclude occurrence at a later return. Success at stage 3 does not establish an actual collision or settle determination on R.

7. Verification and report

Use the established verification procedure with a fresh evidence destination and archive protections in place before writes. Derive current baseline counts from the repository.

Check preservation of all prior signatures and kernel records, the permitted axiom set, the absence of placeholders, and the evaluation boundary. Record failures and reruns accurately.

The report should contain:
- the exact verdict;
- a compact component table, with representative, cell set and condition results;
- explicit counter-witnesses for failed clauses;
- the completeness argument for the candidate population;
- the principal Lean statements and their assumptions;
- any unresolved lookahead obligation;
- verification and preservation results.

Mark a clause “not checked—not needed for exclusion” where appropriate. Do not present it as true or false without proof.

Keep the report concise. No lengthy retrospective provenance appendix is needed; disclose material incidents accurately.

8. Stop line

Do not begin:
- evaluation of stage 4 or later;
- a search for another occurrence;
- empirical runs;
- construction or reachability analysis of a certified twin;
- collision or determination proofs;
- extraction, transducer changes or Addendum 4.

Make one local commit by explicit authorised paths. Do not amend earlier commits, push, tag or change GitHub’s default branch under this commission.

Return the verdict, commit, report path, principal theorem names and the precise remaining question, then stop.
