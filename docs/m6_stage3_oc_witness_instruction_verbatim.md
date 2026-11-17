# Commission — check the proposed stage-3 (OC) witness in Lean (recorded verbatim)

Received 2026-11-17 19:34:48 GMT (the session transcript's stamp on the author's message: 19:34:48.699Z). The message consisted of one pasted block, with nothing typed outside it; the pasted block is the commission and is reproduced below the rule. Recorded 2026-11-17 19:37:14 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before any proof work: before any Lean source, report or evidence file was opened for this milestone and before any Lean code or text of the milestone was written. After the message and before this record the orchestrating session read the repository instructions `AGENTS.md` (99 lines, sha256 `7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66`), the section of its own memory notes on the last Lean milestone (for the procedure), and the formats of its own baseline lists and check script of the previous milestone. It holds the previous milestone's results in its session context, and with them its own earlier stepping of laps 0–2 of the blank history, done in its reasoning against the rule of that milestone and disclosed in the provenance of `docs/m6_odd_cell_occurrence_report.md`; the commission below treats what that stepping suggested as a lead and not as evidence, and so does the session. It has not otherwise begun to reason about the mathematics of this commission. Its clock (`date -u`): at 19:35:04 its first reading, in its first command after the message; the harness working directory had moved to the protected `Turmites` tree at the start of the turn, and every command of the session since the message begins with a `cd` into this repository and names other locations by absolute path (none ran in that tree, read from it or wrote to it); in that command the commission was extracted by script from the session transcript's record of the message into a scratch file (145 lines, 8,274 bytes, sha256 `e2ebcd770980233f96b40cad5f6a47f97dbc07a551f21110b3bced415bd28205`; one pasted block, no code fence, nothing outside it); at 19:36:03 its preflight read HEAD `d5909a46eebe0e8387c1dddd027db803192a671d` on `lean/m6-odd-cell-occurrence-2026-11-16` (equal to the expected baseline named in the commission), repository root `/Users/liamwelsh/Claude/turmite-lean` and an unfiltered working tree of 17 untracked entries (the author's; 1,514 files) with no tracked change and nothing staged, 4,916 tracked files, 77 local branches and 4 tags; between 19:36:25 and 19:36:30 the baseline was hashed (the 4,916 tracked files, a list differing from the one taken before the previous milestone in exactly the two paths of commit `d5909a46`; the 87 tracked directories under `docs`, listed afresh from the repository, 4,339 files, and the author's 1,514 untracked files, both lists identical to those taken before the previous milestone); at 19:36:38 (the reflog's time) the branch `lean/m6-stage3-oc-witness-2026-11-17` was created from that baseline, alone in its command, after a check that no branch of that name existed. Everything below the rule is the commission exactly as pasted.

---

Commission: check the proposed stage-3 OC witness in Lean.

The objective is to settle the specific finite witness suggested after Commission N, using the repository’s exact definitions and kernel-checked proofs. This commission expressly authorises bounded evaluation of stages 0–3 of the blank history. It does not authorise any broader trajectory investigation.

1. Baseline and preservation

Expected baseline:
d5909a46eebe0e8387c1dddd027db803192a671d
Commission N, docs/m6_odd_cell_occurrence_report.md.

Confirm HEAD, the unfiltered working tree and the repository instructions. If HEAD differs, identify the difference before implementation; do not reset or discard anything.

Create a dedicated branch using the actual date. Record this commission verbatim with a clock reading before beginning the proof work.

Preserve:
- Every frozen M6 document, plan, tool, run output, transcript and hash list.
- All existing evidence archives.
- All existing Lean definitions and theorem statements.
- The author’s existing tracked and untracked work.

Do not modify vant-hunts, Turmites, the synced project sources or other reference trees. Work in turmite-lean and designated scratch locations only.

Authorised changes are additive Lean modules, their necessary integration imports, the existing statement/verifier integration required by the established verification procedure, a fresh evidence directory, the verbatim commission and a new correspondence report. Do not revise earlier reports or start a separate corrections milestone.

2. Exact question

Use the repository definitions:

σ_k := lapIter k blank.

The target is an explicit cell w for which

    parity (σ_3 w) = 1
    and
    ¬ GammaCell σ_3 w.

Thus the existential conclusion is:

    ∃ w : Cell,
      parity ((lapIter 3 blank) w) = 1 ∧
      ¬ GammaCell (lapIter 3 blank) w.

Use the actual namespaces and types. The statement above specifies the mathematical target, not an already-elaborated declaration.

“Odd” describes the symbol, not the return index. Being off one arc is insufficient: prove that every side at w is off the stage-3 origin component, or prove an equivalent whole-cell exclusion.

If successful, derive the existential OC statement for the blank history as a corollary.

3. The proposed witness is a lead, not an assumption

The unverified description was:

“At stage 2 there are four right-rotor cells around the origin vertex. Lap 2 passes the north-west one twice, traversing three unvisited cells between those passes. This produces a detaching graze and an odd cell off the origin curve at stage 3.”

Check each part independently. Do not assume the description, its coordinates, its orientation or its indexing is correct. In particular, distinguish the doubly passed cell from the grazed cell proposed as the OC witness.

The earlier mental calculation is not evidence. Record whether the formal calculation confirms, corrects or rejects it.

4. Evaluation boundary

This commission supersedes the previous no-evaluation restriction only within this boundary:

- Constructing and checking σ_0, σ_1, σ_2 and σ_3.
- Checking the frozen geometry of these stages.
- Checking the transitions of laps 0, 1 and 2 needed to obtain σ_3.
- Finite local and component calculations needed for the witness.

A frozen traversal or component proof in the stage-3 tiling is allowed. Executing lap 3 to construct σ_4 is not.

Do not evaluate later stages, search for a later witness, run an unbounded search, or launch an actual-walk simulation. Do not run the M6 validator, CPU/GPU trajectory tools, Golly, benchmarks, external solvers or empirical experiments.

Lean elaboration, kernel checking and bounded proof-producing normalisation are authorised. Any scratch evaluation must remain within this boundary and serves only as a guide: the result must be justified by kernel-checked theorems.

Do not use sorry, admit, new axioms or native_decide. Do not introduce an unchecked computational result into a proof.

5. Proof requirements

Choose the shortest reliable route through the reviewed infrastructure.

Finite tables or explicit symbol fields are acceptable, but prove that they equal the repository’s semantic stages. A theorem about an independently defined toy configuration does not establish the target.

Where a lap is reconstructed, prove its traversal is the complete first directed period, with correct closure and visit counts. Do not infer a complete lap from a path prefix or from a picture.

Reuse the existing all-left and finite-curve results where useful. Their application to the permitted early stages is now authorised.

For the final witness prove:
- Its explicit coordinates in the repository’s convention.
- Its exact stage-3 symbol, hence odd parity.
- Its exclusion from the entire stage-3 origin component.
- Its correspondence to the blank history through the existing lap/return theorems.

For exclusion, a finite closed-component certificate disjoint from the axis edge is acceptable if its closure and coverage are proved. If separate components are used for the cell’s two arcs, cover both. Absence from an incompletely justified traversal is not sufficient.

Prefer a direct proof of the stage-3 proposition. You need not formalise all of Commission N.

If you use the detaching-graze route instead, formalise every paper implication required to reach OC, including the exclusion of the cell’s other arc. Do not import J6 or another paper deduction as an assumption.

6. Outcomes and stopping rules

A. Confirmed:
Produce an explicit kernel-checked stage-3 witness and the OC corollary.

B. Proposed witness rejected:
State exactly which part of the description fails and prove the relevant finite facts. You may inspect another cell within the stage-0–3 representations already constructed, but may not extend the stage bound.

Do not infer ¬OC from failure of the proposed witness. Do not claim that stage 3 contains no witness unless that stronger finite statement has itself been proved.

C. Unresolved:
If the proof cannot be completed within scope, report the exact remaining obligation and the facts already proved. Do not weaken the target or replace it with a conditional theorem presented as success.

Do not claim minimality of stage 3 without excluding witnesses at the earlier permitted stages.

In every outcome, stop before:
- Any stage beyond 3 or a broader empirical run.
- The all-odd, corner-free residual-component occurrence problem.
- Reachability of a certified twin or an actual collision.
- A conclusion about OddBlankReturnDataInjective or determination on R.
- Extraction, transducer changes or Addendum 4.

An OC witness alone establishes none of those further claims.

7. Verification and report

Follow the established repository verification procedure using a fresh destination, with the protected archives covered before any write. Derive the baseline counts from the current repository rather than copying old figures.

Run appropriate Lean builds and preservation checks. Verify that existing signatures and kernel records remain unchanged and that no unapproved axiom or proof placeholder was introduced. Record failures and reruns accurately.

Verification scripts are authorised only insofar as they perform proof and integrity checks; do not invoke any trajectory evaluation outside the explicit boundary.

The concise report must give:
- The exact verdict.
- The witness coordinates and symbol, if confirmed.
- The main theorem statements and their assumptions.
- How finite representations were connected to lapIter and actual history.
- The proof of whole-cell exclusion.
- Which parts of the original description were correct or incorrect.
- The precise evaluation boundary used.
- Verification and preservation results.
- What remains unproved.

Keep paper deductions, exploratory calculations and kernel-checked conclusions distinct. No lengthy retrospective provenance appendix is needed; disclose material incidents accurately.

Make one local commit by explicit authorised paths. Do not amend earlier commits, push, tag or change GitHub’s default branch under this commission.

Return the commit, report path, principal theorem names and verdict, then stop.
