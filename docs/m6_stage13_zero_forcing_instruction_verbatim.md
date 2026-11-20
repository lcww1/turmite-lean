# Commission — formalise the stage-13 paired-change counterexample to universal zero forcing in Lean (recorded verbatim)

Received 2026-11-20 06:17:25 GMT (the session transcript's stamp on the author's message: 06:17:25.914Z). The message consists of pasted text only, with no typed words: one text block of 12,572 characters, made of two blank lines, the harness's opening pasted-content tag, an opening code fence, 241 lines of text, the closing fence and the closing tag. The 241 lines between the fences are reproduced below the rule, exactly as recorded (12,682 bytes with their final line break, sha256 `a8643ba5baad888c834e836a2d5821a623822f9d18ebef25288c70de3b84061d`); the two fence lines and the harness's tags are not part of the text and are not reproduced. The session first typed the text into a scratch file from its context and then extracted the message by script from the session transcript's record (247 lines, 12,747 bytes); lines 5–245 of the extraction and the typed file are byte-identical. Recorded 2026-11-20 06:23:28 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before implementation: before any Lean code or text of the milestone other than this header was written, before any proof attempt, before any scratch file of mathematics, and before the session opened any file of the repository for the content of this milestone. What preceded this record is disclosed here. (1) The preceding message and the push. The author's preceding message, also pasted text only, accepted the stage-13 result, ruled that the session's scratch evaluation in that round "was a real breach of the authorisation", and named this milestone as the next direction. The session recorded it (first clock reading 06:15:36), saved it verbatim, entered the acceptance, the ruling and the direction in its notes, and replied that the push of the stage-13 commit and a new milestone both waited for the author's word. Neither message asks for a push: the stage-13 commit `96321612ed0435b61c950c70142f9ee9d2b3571c` is on no remote, and this milestone's branch starts from it locally. (2) Thought. On reading the commission the session planned the round (the order of the steps; which of the named interfaces to look up; an arrangement in which the subagent reads and proposes while the session writes the intended types itself); sketched in thought how the four propositions of the commission's section 6 would read in Lean, from the commission's wording alone; restated to itself the commission's own outline in section 5 for the corner condition and for the oddness of the supporting cells, without a step beyond it; and recalled from the headings of its own notes that earlier paper milestones of this programme concern run constraints and zero forcing. It attempted no proof step and evaluated nothing. (3) Context. The session carried out the stage-13 milestone on 2026-11-19; its context was compacted after that round's commit and continues from a summary of the round, which holds the statements of the stage-13 theorems, the reviewed stage tables in summary (which cells carry which symbol at stages 12 to 14) and the session's own disclosed scratch evaluation of that round at four cells. With the author's preceding message the harness re-displayed four of the session's own scratch texts of that round (two messages to the subagent and two sections of the report) and, at the head of the continued context, the project notes of the Turmites application and the session's notes index; that index holds the stage-13 result and the session's two disclosed breaches, and since the acceptance note the acceptance, the ruling and one clause naming the author's stated direction. With this message the harness displayed no file. (4) Commands. Every shell command of the session since the message begins with a `cd` into this repository and names other locations by absolute path; none ran in, read from or wrote to the protected `Turmites` or `vant-hunts` trees, and none touched the retained stage-9 scratch replicas. At 06:19:23 the first clock reading, with the state: HEAD `96321612ed0435b61c950c70142f9ee9d2b3571c`, the expected baseline named in the commission (parent `a22ca04e6b083bc6741145ba0144d26ae212906d`, tree `ab30a5ccb7b6a29bc0dc04d80355242cff5df0c0`), on `lean/m6-stage13-residual-components-2026-11-19`; an unfiltered working tree of 17 untracked entries, all the author's (`backups/` and sixteen `docs/postrelease_*` entries; 1,514 files when listed one by one), nothing staged, no tracked file differing from HEAD, no stash; 84 local branches, 84 lines of remote-tracking branches, 4 tags, 5,339 tracked files. Then: the typed copy of the commission; a display of the head and tail of the previous milestone's verbatim record (for the format) and of the previous round's baseline folder; a listing of the names of the session's helper scripts and a display of three of them; the extraction and comparison described above; the derivation of this round's clock helper and baseline script from the previous ones by `sed`. Between 06:21:16 and 06:21:23 the baseline was hashed: the 5,339 tracked files; the 94 tracked directories under `docs`, listed afresh from the repository, with 4,731 tracked files (every line of the previous list present, the 152 new ones being the stage-13 residual-components evidence); and the author's 1,514 untracked files, a list identical to the one taken before the previous milestone. This hashing reads the bytes of every tracked file and displays none. Seven Finder `.DS_Store` files inside seven of those directories are not tracked and are in none of the tracked lists. A further command checked that this milestone's record, report and evidence paths do not exist, that no tracked path has "zero_forcing" or "zeroforcing" in its name in either letter case, and that no branch name contains "m6-stage13-zero-forcing"; the repository instructions `AGENTS.md` have 99 lines and the sha256 recorded in the previous milestones' headers (`7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66`). At 06:21:53 the first entry of the session's clock log was written. At 06:21:58 (the reflog's time) the branch `lean/m6-stage13-zero-forcing-2026-11-20` was created from that baseline, alone in its command; the commission names no branch, and the name follows the earlier ones. The next command confirmed the branch and displayed the session's record-composing script of the previous milestone. Two commands of the session failed before this record, both in read-only displays: an `ls -d` with a shell wildcard for the new names ended "no matches found" (the check was redone without a wildcard, as described), and a `cat -A` (not an option of this system's `cat`) at the end of the comparison command, after the comparison had printed its result; it was not rerun. Everything below the rule is the commissioned text exactly as recorded.

---

Formalise the stage-13 paired-change counterexample to universal zero forcing in Lean. Use the reviewed occurrence theorem and existing certificate machinery. No further stage evaluation, empirical runs or Addendum 4 are authorised.

1. Baseline and preservation

Work in /Users/liamwelsh/Claude/turmite-lean.

Expected HEAD:
96321612ed0435b61c950c70142f9ee9d2b3571c

This is the reviewed stage-13 occurrence milestone, parent a22ca04e.

Confirm HEAD and the unfiltered working tree. If they differ, report the difference without resetting, cleaning or overwriting anything. Create a dedicated local branch and record this commission verbatim with a fresh clock reading before implementation.

Preserve all existing mathematical definitions and theorem statements, evidence archives and author-owned untracked material. Leave retained scratch replicas alone.

Do not modify or execute anything in:
- /Users/liamwelsh/Claude/vant-hunts
- /Users/liamwelsh/Claude/Turmites

All frozen M6 documents, plans, tools, manifests, dumps, run outputs, transcripts and hash lists remain untouched.

2. Objective and exact distinction

The reviewed theorem proves:
  BlankResidualOccurrence 13 stage13Candidate
where stage13Candidate = ⟨(0, 2), south⟩.

Formalise the consequences described in §2 of:
  /Users/liamwelsh/Claude/turmite-lean/docs/m6_all_odd_residual_occurrence_report.md

The objective is an explicit nonzero paired change at the authentic stage-13 base state that:
- belongs to the reviewed class C;
- satisfies every maximal row and column run equation;
- satisfies the registered even half-column constraints;
- vanishes on every side of every corner cell;
- produces a distinct, reflection-invariant certified alternative with the same rotor field and full stored stage record.

Then explicitly refute universal zero forcing over that class, both with the run equations alone and with the half-column and corner conditions added.

This is a counterexample to a sufficient zero-forcing criterion. It is not a counterexample to determination on R. Do not assume or conclude that the certified alternative is another actual blank return.

3. No further stage evaluation

Treat the reviewed occurrence, component, visitedness and lookahead theorems as established inputs.

No new calculation of lap transitions, concrete stage symbols, itineraries, visit counts, visited sets or stage-dependent exchange predicates is authorised—even at already reviewed stages.

In particular:
- Do not apply lap 14 or construct anything at stage 15.
- Do not recompute the stage-13 or stage-14 tables.
- Do not evaluate Exchanged directly at a concrete stage.
- Do not run #eval or #reduce on history-dependent objects.
- Do not simulate the walk, search returns or test reachability.
- No Golly, CPU/GPU jobs, empirical witnesses, benchmarks or extracted execution.

Symbolic definitions of the paired change and changedField are authorised. Prove their properties through reviewed identities; do not enumerate the changed field or construct a numerical table of its values.

Ordinary abstract algebra, finite Side/Tile/Parity case proofs and arithmetic such as the oddness of 13 are permitted. Symbolic use of reviewed theorems mentioning lapSymbols or stageRecord is permitted; computing a successor field through those definitions is not.

Normal compilation and the established verification pipeline are authorised. They may re-check existing proofs. Distinguish that from new stage calculations. Mere elaboration may expose a term naming a successor symbol: do not confuse such exposure with numerical evaluation, or claim that no such term exists without checking.

The boundary applies to every participant, proof, probe, scratch file and negative control. If an essential step appears to require new stage evaluation, stop with the exact obligation instead of extending the authorisation.

4. Fix the objects and derive class membership

Use the existing definitions, with notation or thin wrappers as needed:

  σ := lapIter 13 blank
  V := visitedIter 13 blank emptyVisited
  p := stage13Candidate
  δ := pairChange σ p
  σ′ := changedField σ δ

Use raw reflectHalfEdge, as pairChange does. Do not substitute reflectEntry.

Prove, without additional hypotheses in the final stage-13 statements:
- δ p = 1, hence δ ≠ (fun _ => 0);
- AdmissibleChange σ V δ;
- ∀ q, δ (reflectHalfEdge q) = δ q;
- ∀ q, MeetsLine (tiling σ) q → δ q = 0.

These are exactly the three conditions defining the reviewed class C: admissibility, reflection invariance, and vanishing on every component meeting the mirror line.

Derive the required reflection invariance, certificate and distinctness of the two components from the reviewed blank-history and stage-13 theorems. Do not supply these as new assumptions.

Relevant existing interfaces include:
- stage13_candidate_residual;
- stage13_candidate_stageAnchorFree;
- stage13_candidate_not_meetsLine;
- stageCertificate;
- pairChange_admissible;
- pairChange_reflect;
- pairChange_self;
- pairChange_zero_of_meetsLine;
- symmetric_alternative_of_not_meetsLine.

Confirm exact signatures before use.

5. Prove the missing bridge to the constraints

Prefer reusable symbolic lemmas where they simplify the proof, but keep this milestone focused. The mandatory result is the closed stage-13 counterexample.

Derive the supporting geometry and labels:
- the component and its mirror are distinct and share no cell;
- every supporting cell is odd;
- each supporting cell carries exactly one arc of the pair;
- δ is 1 on exactly one entry side at such a cell and zero on both entry sides elsewhere.

Do not assume the one-arc property. Derive it from the certificate cell equation, constancy of certificate labels on components, all-oddness and separation of the two mirror components. Address the cancelling both-arcs case explicitly.

For the corner condition, derive reflection preservation of the corner predicate for the actual reflection-invariant V. The original component’s corner avoidance must be transported to its mirror. Conclude:
  ∀ x, IsCornerCell V x → ∀ s, δ ⟨x, s⟩ = 0.

For the run equations, prove:
  ∀ L j y₀,
    MaximalColumnRun V j y₀ L →
    columnChangeParity σ δ j y₀ L = 0

and:
  ∀ L x₀ y,
    MaximalRowRun V x₀ y L →
    rowChangeParity σ δ x₀ y L = 0.

Use the reviewed label-balance and parity-count machinery, including:
- column_run_label_balance;
- row_run_label_balance;
- entryLabelSum_eq_mask_add_two_both;
- the reviewed definitions of columnChangeCount, rowChangeCount and their parities.

Derive the zero boundary labels from admissibility. Do not assume a run constraint or an equality with another return to prove these equations.

Keep signed integer identities and reduction modulo two/four distinct. Include every maximal run, with arbitrary integer coordinates and L = 0. Do not replace this universal statement by a finite sample or an enumeration of the visible runs.

For half-columns, prove the stronger paper-bridge form:
  ∀ (u : Int) (L : Nat),
    V (u, (L : Int)) = false →
    columnChangeParity σ δ u 0 L = 0.

Derive the lower boundary zero from vanishing on line-meeting components, using axisHalfEdge and the reviewed mirror-line lemmas; derive the upper boundary zero from admissibility. Use column_label_balance_of_zero_boundary and the same parity-count argument.

Then state explicitly the registered consequence for even u ≠ 0. Do not silently identify the stronger all-column statement with the narrower family registered in the earlier report.

6. State and refute the precise zero-forcing propositions

Use existing predicates where available. Otherwise introduce transparent wrappers with exactly these meanings:

C13 δ:
  AdmissibleChange σ V δ,
  reflection invariance of δ,
  and δ zero on every component meeting the mirror line.

Z13 δ:
  all maximal-column-run and maximal-row-run parity equations above.

HC13 δ:
  for every even nonzero column u and every L with V(u,L) = false,
  columnChangeParity σ δ u 0 L = 0.

Cor13 δ:
  δ vanishes on every side of every corner cell of V.

Do not add reachability, actual-return-difference, finite-support, or witness-specific restrictions to C13.

Prove an explicit bundled counterexample using the defined δ:
  C13 δ ∧ Z13 δ ∧ HC13 δ ∧ Cor13 δ ∧ δ ≠ (fun _ => 0).

Also prove the negations:
  ¬ (∀ ε : Labels, C13 ε → Z13 ε → ε = (fun _ => 0))

and:
  ¬ (∀ ε : Labels,
       C13 ε → Z13 ε → HC13 ε → Cor13 ε →
       ε = (fun _ => 0)).

Names may differ, but preserve these quantifiers and domains exactly. The final theorems must have no unproved occurrence, certificate, reflection, run-balance or nonzero premise.

Explain that this refutes universal zero forcing over certified class-C alternatives at an authentic odd base return. It does not refute a statement restricted to differences between two actual returns.

7. Certified alternative and unchanged permitted data

Using the reviewed construction, prove for σ′:
- σ′ ≠ σ;
- ReflInvariant σ′;
- equality of the full rotor fields and tilings;
- stageRecord σ′ V = stageRecord σ V, including the dependent fields;
- existence of a certificate for σ′ with the same visited-set parameter V and the same origin label;
- the certificate label at every half-edge is the original label plus δ, hence flips at p and its mirror.

Use stageCertificate and the reviewed origin-label theorem; derive the stage-13 label convention rather than assuming it.

Keep “same visited-set parameter in the certificate” distinct from “visited history of another trajectory”. Do not assert the latter.

Do not evaluate σ′ numerically. Do not claim it is reachable or unreachable, identify it with a later stage, or invoke a second return’s correctness as a premise.

Do not infer that an M6 query requesting this label actually occurs. No request-occurrence or oracle-necessity claim is commissioned.

8. Verification and preservation

Use the pinned toolchain and ordinary kernel-checked proofs. No sorry, admit, new axiom, native_decide or untrusted computation shortcut.

The reviewed baseline contains:
- 6,497 named signatures;
- 11,239 kernel records.

Preserve every prior signature and kernel record unchanged. Explain the new declarations and auxiliaries and audit their axioms.

Use additive modules. Limit modifications of existing files to necessary imports, verifier integration and the regenerated statement listing. Leave earlier reports and all historical evidence unchanged.

Use a genuinely fresh evidence destination, for example:
  /Users/liamwelsh/Claude/turmite-lean/docs/m6_stage13_zero_forcing_evidence

Run the established verifier and preservation checks. Independently recompile the new modules and check the principal theorem statements against the intended types.

Use meaningful negative controls that do not trigger stage evaluation. Distinguish rejection of a proposed proof from refutation of its proposition; classify timeouts separately.

Audit new proofs and probes for history-dependent computation. Content searches and audit scripts must respect their stated reading boundaries. Keep failed logs and report reruns honestly.

If the bridge fails, retain the sound partial results and identify the obstruction. Do not weaken the class or constraint families to manufacture the advertised counterexample.

9. Report, commit and stop

Write a concise report at:
  /Users/liamwelsh/Claude/turmite-lean/docs/m6_stage13_zero_forcing_report.md

Include:
- the exact counterexample and zero-forcing propositions refuted;
- the correspondence with §2 of the earlier occurrence report;
- which paper deductions are now kernel-checked;
- the proof of unchanged data and the certificate-level status of σ′;
- verification, preservation and evaluation-scope checks;
- independently reproduced checks versus evidence merely read;
- any obstruction or deviation.

State plainly:
“Universal zero forcing by these constraint families fails at stage 13. Determination on R and OddBlankReturnDataInjective remain unresolved because the alternative has not been shown to be another actual blank return.”

Use that sentence only if every required theorem closes.

After verification, make one local commit by explicit paths. Do not push, tag, amend earlier commits, change GitHub’s default branch or remove retained scratch replicas.

Stop after the report and commit. No further stage evaluation, reachability investigation, empirical run, frozen M6 rerun, extraction, transducer modification or Addendum 4.
