# Commission — a paper-only reachability-obstruction audit of `stage13Alternative` (recorded verbatim)

Received 2026-11-20 21:16:48 GMT (the session transcript's stamp on the author's message: 21:16:48.882Z). The message consists of pasted text only, with no typed words: one text block of 12,639 characters, made of two blank lines, the harness's opening pasted-content tag, 253 lines of text, the closing tag and a final empty line; it has no code fence. The 253 lines between the tags are reproduced below the rule, exactly as recorded (12,660 bytes with their final line break, sha256 `cb70c690816c69ed7519917d4a7ec25c81961b18314de428818640315ddd28a9`); the harness's tags are not part of the text and are not reproduced. The session extracted the message by script from the session transcript's record (the whole block: 257 lines, 12,717 bytes); it did not retype it. Recorded 2026-11-20 21:20:53 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before the mathematical audit began: before any text of the milestone other than this header was written, before any scratch file of mathematics, and before the session opened any file of the repository for the content of this milestone. What preceded this record is disclosed here. (1) The preceding message and the push. The author's preceding message (the author's own words: one text block without pasted-content marking, stamped 18:54:30.657Z) accepted the stage-13 zero-forcing milestone, said "Push it.", and named this audit as "the next useful milestone". On those words the session pushed the branch `lean/m6-stage13-zero-forcing-2026-11-20` between 18:55:54 and 18:56:37 (one new remote branch at `b6ba91b844fe86ecb8311e36dd6981ab87f798a8`; the remote's tags and default branch unchanged; the push carried that commit and its parent `96321612ed0435b61c950c70142f9ee9d2b3571c`, whose own branch name is not on the remote), recorded the direction in its notes, replied that it had not started the next milestone, and did nothing further until this message. (2) Thought. On reading the commission the session planned the round: the order of the steps; an arrangement in which one subagent reads and drafts while the session checks every citation and re-derives every deduction; that only two documents are authorised, so that the session's process record stays in its scratch area; and that no Lean may be compiled by anyone, so that statements are to be checked by reading source text and the committed statement listing. In that planning it restated to itself, from the commission's own wording in section 5(b), that a visited set which only grows and is equal at two returns is the same at every return between them — one step, which the commission itself asks to be derived — and it listed which of the commission's required deductions it would re-derive itself (the conditional implication of section 2, the consequence of equal visited sets, the content of the non-repetition theorems). It recalled from the headings of its own notes, displayed to it earlier in the day, the titles of the earlier paper milestones of this programme (return bounds, last contact, planar enclosure, interval flux, run constraints, residual components, the origin-curve question). It attempted no further deduction, opened no file for the mathematics, and evaluated nothing. (3) Context. The session carried out the zero-forcing milestone earlier on 2026-11-20; its context was compacted during that round and continues from a summary of it, which holds the statements of the zero-forcing theorems and that round's deviations; during that round's closing checks the session displayed, in the present context, the four definitions `C13`, `Z13`, `HC13` and `Cor13`. The session was resumed for this message: the harness re-displayed the session's notes index (which holds the zero-forcing result, its acceptance and push, the standing rules, and one clause saying that the author's stated direction for the next milestone is in the notes and that nothing was to be started before a commission), and it announced a change of the session's primary working directory to the application project's tree and, with the result of the session's first command, a change back to this repository. With this message the harness displayed no file of this repository. (4) Commands. Every shell command of the session since the message begins with a `cd` into this repository and names other locations by absolute path; none ran in, read from or wrote to the protected `Turmites` or `vant-hunts` trees, and none touched the retained stage-9 scratch replicas; the first command printed this repository as its working directory. At 21:18:12 the first clock reading, with the state: HEAD `b6ba91b844fe86ecb8311e36dd6981ab87f798a8`, the expected baseline named in the commission, on `lean/m6-stage13-zero-forcing-2026-11-20`; an unfiltered working tree of 17 untracked entries, all the author's (`backups/` and sixteen `docs/postrelease_*` entries), nothing staged, no tracked file differing from HEAD; 85 local branches, 4 tags, 5,453 tracked files; no branch of the proposed name, and neither authorised document path in existence. Then: a display of the session's own record-composing and baseline scripts of the previous round (scratch files, for the format); the extraction described above (21:18:39); the derivation of this round's clock helper and baseline script from the previous ones by `sed`. Between 21:18:53 and 21:19:01 the baseline was hashed: the 5,453 tracked files; the 95 tracked directories under `docs`, listed afresh from the repository, with 4,841 tracked files (every line of the previous list present, the 110 new ones being the zero-forcing evidence); and the author's 1,514 untracked files, a list identical to the one taken before the previous milestone. This hashing reads the bytes of every tracked file and displays none. Seven Finder `.DS_Store` files inside seven of those directories are not tracked and are in none of the tracked lists. At 21:19:33 the first entry of the session's clock log was written. At 21:19:38 (the reflog's time) the branch `lean/m6-stage13-reachability-audit-2026-11-20`, the name the commission prefers, was created from that baseline, alone in its command. The next command (21:19:46) confirmed the branch, the baseline's parent `96321612ed0435b61c950c70142f9ee9d2b3571c` and tree `ecb64ec287fc7d9aa083821510d32fd8cb6a0cd5`, the absence of a stash and the counts (86 local branches, 85 lines of remote-tracking branches, 1,514 untracked files when listed one by one); checked that no tracked path has "reachab" in its name in either letter case and that the repository instructions `AGENTS.md` have 99 lines and the sha256 recorded in the previous milestones' headers (`7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66`); and displayed the first lines of the previous milestone's verbatim record, for the format. No command of the session failed before this record. Everything below the rule is the commissioned text exactly as recorded.

---

Conduct a paper-only reachability-obstruction audit of stage13Alternative. Preserve frozen M6 files. No further stage evaluation, empirical runs or Addendum 4 are authorised.

1. Baseline and permitted changes

Work in /Users/liamwelsh/Claude/turmite-lean.

Expected HEAD:
b6ba91b844fe86ecb8311e36dd6981ab87f798a8

This is the reviewed stage-13 zero-forcing milestone, parent 96321612.

Confirm HEAD and the unfiltered working tree. If they differ, report the difference without resetting, cleaning or overwriting anything.

Create a dedicated local branch, preferably:
lean/m6-stage13-reachability-audit-2026-11-20

Record this commission verbatim with a fresh clock reading before beginning the mathematical audit.

Authorised repository changes: exactly two new documents:
- /Users/liamwelsh/Claude/turmite-lean/docs/m6_stage13_reachability_audit_instruction_verbatim.md
- /Users/liamwelsh/Claude/turmite-lean/docs/m6_stage13_reachability_audit_report.md

No existing tracked file may change. Preserve all evidence archives and author-owned untracked material. Leave retained scratch replicas alone.

Do not modify or execute anything in:
- /Users/liamwelsh/Claude/vant-hunts
- /Users/liamwelsh/Claude/Turmites

All frozen M6 documents, plans, tools, manifests, dumps, run outputs, transcripts and hash lists remain untouched.

2. Exact question

Use the reviewed objects:

  σ₁₃ := lapIter 13 blank
  V₁₃ := visitedIter 13 blank emptyVisited
  δ₁₃ := stage13Change
  σ′  := stage13Alternative

The primary reachability question is:

  ∃ s : Nat,
    s % 2 = 1 ∧
    lapIter s blank = σ′ ∧
    visitedIter s blank emptyVisited = V₁₃.

Do not weaken this to existence of a certificate, a configuration, another starting field, or an arbitrary history.

Audit whether existing dynamical theorems exclude this proposition, supply an additional necessary condition that could exclude it, or leave it unresolved.

The known theorem σ′ ≠ σ₁₃ gives s ≠ 13 under the proposed equality. Analyse the cases s < 13 and 13 < s separately where relevant. Do not silently assume that a possible second return must be later.

Also establish on paper the precise conditional implication from such an s to an actual failure of OddBlankReturnDataInjective, using the repository’s definitions and bridges. Derive equality of permitted data; do not replace it by an informal assertion that “the records look the same”.

Conversely, excluding this particular σ′ would not prove determination on R: other alternatives and other base returns would remain.

3. Paper-only boundary

Read source files, theorem statements, reports and existing evidence. Perform symbolic reasoning from them.

Do not:
- write or modify Lean source;
- compile Lean, run Lake, invoke either verifier, or create executable theorem probes;
- run #eval, #reduce, a solver, trajectory simulator or candidate enumeration;
- reconstruct or extend any stage table;
- calculate new concrete stage symbols, visited sets, itineraries, visit counts, crossing counts or exchange predicates;
- evaluate σ′ numerically;
- step the blank walk forward or backward;
- investigate another return by calculation;
- run Golly, CPU/GPU work, empirical witnesses or benchmarks.

The boundary applies to every participant and all scratch work.

You may quote and apply previously proved facts about stages 13 and 14. You may derive logical consequences of named theorems. You may not reduce history-dependent definitions to obtain new concrete values, including through an exchange predicate or a failed probe.

Ordinary symbolic algebra and abstract finite-type reasoning are permitted. Keep these distinct from evaluating the particular history or alternative.

Read-only scripts for repository state, hashing, citation checking and text bookkeeping are permitted. They must not perform mathematical searches or dynamical calculations. Restrict content searches to the files needed; audit tools must respect their stated reading boundaries.

4. Start with an exact inventory of what is already known

Read the reviewed zero-forcing report and both new modules. Confirm the meanings and hypotheses of:

- C13, Z13, HC13 and Cor13;
- stage13_zero_forcing_counterexample;
- stage13_not_zero_forcing_runs;
- stage13_not_zero_forcing_all;
- the distinctness, reflection, rotor, tiling, stage-record and certificate theorems for stage13Alternative.

Keep three levels separate:

A. Kernel-checked conclusions already available.
B. New paper deductions from those conclusions.
C. Proposed or missing assumptions.

The alternative is already known to satisfy:
- the certificate equations;
- class-C admissibility, reflection invariance and line-component vanishing;
- every maximal row and column run equation;
- the stronger all-column half-column result, hence the registered even-column family;
- the corner condition;
- equality of the full rotor field, tiling and stored stage record;
- a certificate with the same visited-set parameter and origin label.

These conditions cannot be presented again as unresolved tests or new obstructions.

The certificate’s visited-set parameter is not evidence that an actual blank history attains it together with σ′.

5. Audit candidate dynamical obstructions

Organise the audit by mathematical content, not by the number of files inspected. For each potentially useful condition:

- state it precisely;
- identify the existing theorem and all its hypotheses;
- derive what the proposed second return would imply;
- say whether the condition is already satisfied, genuinely excludes σ′, introduces an unproved obligation, or merely restates the reachability/determination question;
- explain whether it adds information beyond C13, Z13, HC13 and Cor13.

Prioritise these areas.

(a) Integer counts and chronological information

Inspect the interval-visit, finite-flux, axis, return-separation and actual-history bridges.

Distinguish:
- natural crossing or departure counts;
- abstract lap counts;
- signed integer identities;
- congruences modulo two or four.

Do not promote a congruence to equality of natural counts. In particular, verify the exact bridge between abstract lap visit quantities and actual departures before using either interchangeably.

Investigate whether nonnegativity, interval count identities, boundary conditions or chronological consistency impose information absent from the certificate and run equations.

If a proposed obstruction requires a lift from modular data to integer counters, state the lift problem and its quantifiers. Existence of a static integer assignment would still not establish that a single legal trajectory realises it.

(b) Equal visited sets and confinement

Use monotonicity of visitedness and the reviewed confinement/duration results.

Derive what V_s = V₁₃ forces throughout the interval between the two returns. Keep the cases s < 13 and s > 13 explicit.

Distinguish a bound on elapsed walk time from a bound on the return index. A finite bound can justify a complete search in principle; it does not authorise executing that search here.

Do not infer that confinement is impossible merely from eventual unboundedness.

(c) Non-repetition and label separation

Audit the exact consequences of core-state non-repetition, stage-field injectivity and returns_label_separation.

The proposed fields are already distinct. A theorem requiring distinct fields or some changed label may therefore be satisfied rather than contradictory. Check this explicitly.

Do not use stage-field injectivity as though it asserted injectivity of the permitted data.

(d) Last contact, formation and frontier history

Inspect the reviewed persistence, last-contact, formation and frontier arguments where they could constrain this particular change.

Separate facts about one authentic base history from comparisons requiring a second actual history. Do not assume that a component’s history, formation stage or label is determined by the permitted data.

A criterion equivalent to OddBlankReturnDataInjective or the existing unsupported implication (U) is not a new obstruction. Identify circular reformulations plainly.

The first occurrence of BlankResidualOccurrence at 13 does not, by itself, exclude σ′ at an earlier return. Any use of that minimality needs a proved transfer of the relevant occurrence predicate to the proposed alternative.

(e) Further actual-history conditions

Inspect the additional necessary collision conditions explicitly left unanalysed by the earlier planar, residual-run and occurrence reports.

For each, determine whether:
- it is genuinely additional;
- its hypotheses can be obtained here;
- its application is symbolic within this commission;
- or it would require new stage evaluation.

Do not call a condition independent merely because it has a different formulation. Do not claim it follows from the existing constraints without a derivation.

(f) Reconstruction or reversibility proposals

If forward or backward reconstruction is considered, audit its required inputs, termination and connection to the authentic blank start.

Do not perform reconstruction. A unique predecessor rule, a certificate or local consistency alone does not establish that iterating the rule reaches the blank start.

6. Required synthesis

Give a compact obstruction table with columns:

- precise condition;
- source and hypotheses;
- consequence under the proposed second return;
- status for σ′;
- additional information or missing lemma.

Use clear statuses:
- already satisfied;
- exclusion proved on paper;
- new necessary condition, application unresolved;
- circular/reformulation;
- outside the permitted method.

Then give the strongest supported verdict:

A. A rigorous paper exclusion of the exact reachability proposition.
B. A rigorous paper realisation, if one follows symbolically without prohibited evaluation.
C. A genuinely additional necessary condition, with the exact remaining obligation.
D. No additional obstruction established.

Do not force a positive result. A carefully justified D is preferable to relabelling the existing constraints or assuming the missing history.

For A or B, provide the full deduction and a premise ledger. Label it as a paper result, not kernel-checked.

For C, state the proposed lemma precisely enough to become a future Lean commission. Explain why its hypotheses are available or identify which remain unproved.

For D, explain what the audit rules out as a route and identify the smallest unresolved distinction between the certified alternative and an actual return.

If the only concrete route left is a finite search, describe symbolically what completeness would require. Do not run it or imply that this commission authorises it.

7. Recommend one next step

Recommend one focused next milestone, supported by this audit.

Prefer a theorem or paper question that introduces information specific to actual histories. Do not default to further odd-stage enumeration: the residual occurrence and the zero-forcing counterexample are already established.

Explain:
- the exact new statement sought;
- what it would resolve if proved;
- what would remain open;
- whether it can be pursued without new evaluation.

Do not commission the next step yourself.

8. Report and verification

Keep the mathematical report concise: approximately 2,000–3,000 words for the main argument, with a compact citation/premise appendix if needed. Avoid exhaustive audit tables unrelated to the conclusions.

Include:
- the exact reachability question;
- the established baseline;
- the obstruction table;
- the strongest deduction and its status;
- the remaining gap;
- the single recommended next step.

Check every load-bearing citation against the exact source statement. Distinguish deductions you re-derived from arguments merely read. Record material deviations briefly; keep detailed process logs in the authorised scratch area.

Before committing, verify that every pre-existing tracked file and protected archive remains byte-identical and that author-owned untracked material is unchanged. No Lean build or verifier is needed or authorised for this paper-only audit.

9. Commit and stop

Make one local commit containing only the two authorised new documents, by explicit paths.

Do not push, tag, amend earlier commits, change GitHub’s default branch, remove retained scratch replicas or alter earlier reports.

Stop after the report and commit. No implementation, further stage evaluation, reachability search, empirical run, frozen M6 rerun, extraction, transducer modification or Addendum 4.
