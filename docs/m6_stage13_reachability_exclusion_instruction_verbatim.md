# Commission — append two review corrections and formalise the stage-13 reachability exclusion in Lean (recorded verbatim)

Received 2026-11-20 23:28:37 GMT (the session transcript's stamp on the author's message: 23:28:37.924Z). The message consists of pasted text only, with no typed words: one text block of 12,107 characters, made of two blank lines, the harness's opening pasted-content tag, 266 lines of text, the closing tag and a final empty line; it has no code fence. The 266 lines between the tags are reproduced below the rule, exactly as recorded (12,211 bytes with their final line break, sha256 `6c4164ee0a1e2fe9e594b2ea53699a06d19ceff196992ee96d4fccba6d27d43d`); the harness's tags are not part of the text and are not reproduced. The session extracted the message by script from the session transcript's record; it did not retype it. Recorded 2026-11-20 23:33:04 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before implementation: before any Lean text, correction text or other text of the milestone than this header was written, before any proof attempt, and before the session opened any file of the repository for the content of this milestone. What preceded this record is disclosed here. (1) The preceding round. The session carried out the paper-only reachability audit (commit `4e2dbd47e4f64951b95b35c5eab717982c34f1d5`, committed 23:14:31) and reported it to the author; the author's next message is this commission. It names the audit's deductions as reviewed and gives two corrections to its report; it contains no word on pushing, so the audit commit is on no remote and this milestone's branch starts from it locally. (2) Thought. On reading the commission the session planned the round (a two-phase Lean milestone with one subagent; the session itself appends the correction section first and fixes the statement texts from the commission's wording; rejected-proof controls only of shapes that cannot make the elaborator compare a history-dependent term with a different term, and none that shifts an index). It sketched in thought how the commissioned statements read in Lean and which intermediate statements the bullets of the commission's section 6 call for; it restated to itself the commission's own outline of O1 (three list facts, two visitedness values, the inequality); it identified which sentences of the audit report the two corrections concern; and it recalled the statements of the reviewed theorems that the audit used, which were displayed to it during the audit. It attempted no proof step, wrote no Lean, evaluated nothing, and did not open the three lists named in section 7. (3) Context. The audit was carried out in the same context, which has not been compacted since the session was resumed at 21:16; it therefore holds everything displayed during the audit: the printed statements of the theorems cited there, the subagent's analysis, lines 1–60 and 120–189 of `BlankStage1213.lean` (among them the two cell lists of stage 12), and the session's own sealed note with its three disclosed thought-level steps. With this message the harness displayed no file. (4) Commands. Every shell command of the session since the message begins with a `cd` into this repository and names other locations by absolute path; none ran in, read from or wrote to the protected `Turmites` or `vant-hunts` trees, and none touched the retained stage-9 scratch replicas. At 23:31:22 the first clock reading (the local clock reads the same date), with the state: HEAD `4e2dbd47e4f64951b95b35c5eab717982c34f1d5`, the expected baseline named in the commission (parent `b6ba91b844fe86ecb8311e36dd6981ab87f798a8`, tree `ecae2093a3f6ebd22d30e4c2458edd89c66fcab3`), on `lean/m6-stage13-reachability-audit-2026-11-20`; an unfiltered working tree of 17 untracked entries, all the author's (`backups/` and sixteen `docs/postrelease_*` entries; 1,514 files when listed one by one), nothing staged, no tracked file differing from HEAD, no stash; 86 local branches, 85 lines of remote-tracking branches, 4 tags, 5,455 tracked files; no branch and no tracked path named after this milestone. Then: the extraction described above (23:31:43); the derivation of this round's clock helper and baseline script from the previous ones by `sed`. Between 23:31:44 and 23:31:51 the baseline was hashed: the 5,455 tracked files (the previous list and the two documents of the audit); the 95 tracked directories under `docs`, listed afresh from the repository, with 4,841 tracked files (the same list as before the audit); and the author's 1,514 untracked files, a list identical to the one taken before the previous milestone. This hashing reads the bytes of every tracked file and displays none. Seven Finder `.DS_Store` files inside seven of those directories are not tracked and are in none of the tracked lists. At 23:32:11 the first entry of the session's clock log was written. At 23:32:15 (the reflog's time) the branch `lean/m6-stage13-reachability-exclusion-2026-11-20` was created from that baseline, alone in its command; the date in its name is the actual date. The next command (23:32:22) confirmed the branch and the count of 87 local branches, checked that the repository instructions `AGENTS.md` have 99 lines and the sha256 recorded in the previous milestones' headers (`7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66`), and listed this milestone's record, report and evidence paths: none exists (the listing's three "No such file" lines are the intended answer). No command of the session failed before this record. Everything below the rule is the commissioned text exactly as recorded.

---

Append the two review corrections and formalise the stage-13 reachability exclusion in Lean, including O1 from the reviewed finite lists. Preserve frozen M6 files. No new stage evaluation, empirical runs or Addendum 4.

1. Baseline and protocol

Work in /Users/liamwelsh/Claude/turmite-lean.

Expected HEAD:
4e2dbd47e4f64951b95b35c5eab717982c34f1d5

This is the paper-only stage-13 reachability audit, parent b6ba91b844fe86ecb8311e36dd6981ab87f798a8.

Confirm HEAD and the unfiltered working tree. If the baseline differs, report the difference without resetting, cleaning or overwriting anything.

Create a dedicated local branch, using the actual date:
lean/m6-stage13-reachability-exclusion-YYYY-MM-DD

Record this commission verbatim with a fresh clock reading before implementation. Preserve author-owned untracked material, all existing evidence archives and retained scratch replicas.

Do not modify or execute anything in:
- /Users/liamwelsh/Claude/vant-hunts
- /Users/liamwelsh/Claude/Turmites

All frozen M6 documents, plans, tools, manifests, dumps, run outputs, transcripts and hash lists remain untouched.

2. Append the two corrections first

Append a dated correction section to:
docs/m6_stage13_reachability_audit_report.md

Preserve every existing byte as an exact prefix. Quote the affected wording and correct it without rewriting the historical report or its verdict C.

Correction A:
The obstruction table’s “first occurrence at 13” row lists “an occurrence for (σ′, V₁₃)” as a consequence. This is incorrect: the report’s NoOcc argument establishes no occurrence for that pair. Minimality therefore supplies no contradiction through this route. Make the table’s intended reading explicit.

Correction B:
Withdraw the broad statements that the certificate, run families and record “see only parities”, and that C13, Z13, HC13 and Cor13 concern no stage but 13. Their definitions also involve geometry, visitedness and registered lookahead. The precise conclusion is that the concrete alternative satisfies these constraints, while they do not enforce the chronological extremal-cell requirement for two actual returns.

Do not claim a broader independence theorem than the established counterexample supports.

3. Mathematical objective and scope

Use the unchanged objects:

  σ₁₃ := lapIter 13 blank
  V₁₃ := visitedIter 13 blank emptyVisited
  δ₁₃ := stage13Change
  σ′  := stage13Alternative

The principal target is exactly:

  ¬ ∃ s : Nat,
      s % 2 = 1 ∧
      lapIter s blank = stage13Alternative ∧
      visitedIter s blank emptyVisited =
        visitedIter 13 blank emptyVisited

This excludes this particular alternative with the specified visited set at an odd blank return.

Do not silently strengthen the conclusion to:
- exclusion of the alternative at every return regardless of visitedness;
- exclusion of every certified alternative;
- OddBlankReturnDataInjective;
- determination on R;
- absence of all collisions.

The later-return exclusion below is deliberately stronger in its own scope: it needs neither equal visited sets nor oddness.

4. General chronological obstruction

First derive a reusable return-level consequence of extremal_single_visit.

For any block-aligned start σ₀ and indices i < j, equal full rotor fields at the two returns imply that some cell changes and was even at the earlier return:

  ∀ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i j : Nat),
    i < j →
    (∀ x, rotorOf (lapIter j σ₀ x) =
          rotorOf (lapIter i σ₀ x)) →
    ∃ x : Cell,
      lapIter j σ₀ x ≠ lapIter i σ₀ x ∧
      parity (lapIter i σ₀ x) = 0

Derive the required actual-time ordering, common head cell and heading, and field identities through the reviewed return-time theorems. Do not assume them.

Retain the stronger “later symbol = earlier symbol + 1” conclusion if useful.

Derive the general corollary: a same-rotor alternative whose changed cells are all odd at the base return cannot be a later return of the same history.

No oddness of the indices, reflection hypothesis, visited-set equality, admissibility or certificate assumption should be added to the basic chronological theorem. Those are not hypotheses of the existing extremal argument.

5. Specialise to stage13Alternative

Derive, without calculating the alternative numerically:

- every cell where stage13Alternative differs from σ₁₃ is in changeMask stage13Change;
- every such cell is odd in σ₁₃;
- the rotor fields agree;
- therefore:

    ∀ s : Nat, 13 < s →
      lapIter s blank ≠ stage13Alternative

Use the reviewed changed-field lemmas, stage13Change_changeMask_iff, stage13Change_support_odd and stage13Alternative_rotor.

Exclude s = 13 separately through stage13Alternative_ne.

6. Formalise the paper window lemma

Under the exact proposed second-return hypotheses, prove:

  ∀ s : Nat,
    s % 2 = 1 →
    lapIter s blank = stage13Alternative →
    visitedIter s blank emptyVisited =
      visitedIter 13 blank emptyVisited →
    s < 13 ∧
    s ≤ 9 ∧
    s % 4 = 1 ∧
    visitedIter 9 blank emptyVisited =
      visitedIter 13 blank emptyVisited

Follow the reviewed deductions, making the dependencies explicit:

- Derive BlankReturnDataEq from the visited-set, rotor and complete stage-record equalities. Do not assume a common package or admissible actual-history difference.
- Derive the actual-history change at the earlier return using the reviewed collision/classification theorem.
- Derive that its changed cells avoid the first three relevant origin curves, using admissibility and the reviewed confinement result.
- Since at least one cell changes before return 13, derive s ≤ 9 through untouchedness and iteration.
- Derive s % 4 = 1 from the axis-column symbol-flux identity and the stronger stage13Change_half_column theorem, which includes column zero. The registered nonzero-even-column family alone does not cover the axis.
- Derive V₉ = V₁₃ from visitedness monotonicity and the actual return-time bridges.

Handle the Nat/Int modulo conversion explicitly.

Do not prove these intermediate results by contradiction from O1 or from the final exclusion. Preserve their independent mathematical content.

7. Prove O1 from reviewed lists

Explicit permission is granted to apply previously proved facts about earlier stages symbolically.

Explicit permission is also granted for finite membership checks on the three existing literal lists:

- blankCore
- blankRing
- blankLap10Trace, with HalfEdge.cell projected

This permission is limited to the comparison needed for O1. It does not authorise replaying lap 10 or recomputing a visited set.

Use the witness cell (2, 2).

From the existing lists, prove:
- (2, 2) ∉ blankCore;
- (2, 2) ∉ blankRing;
- (2, 2) ∈ blankLap10Trace.map HalfEdge.cell.

Then apply, as theorems:
- visitedIter_nine_blank;
- visitedIter_thirteen_blank.

Derive the two visitedness values and conclude:

  visitedIter 9 blank emptyVisited ≠
    visitedIter 13 blank emptyVisited

The semantic visitedness conclusions must come from those reviewed theorems. Do not unfold visitedIter, lapIter, lapVisited, lapSymbols, itinerary or the walker to decide them.

Ordinary kernel-checked decide on the isolated literal-list membership goals is permitted. Do not apply decide to the unreduced semantic O1 goal.

8. Close the principal theorem

Combine the independently proved window lemma with O1 to prove the exact negated existential in section 3.

Also provide its pointwise form:

  ∀ s : Nat,
    s % 2 = 1 →
    visitedIter s blank emptyVisited =
      visitedIter 13 blank emptyVisited →
    lapIter s blank ≠ stage13Alternative

Keep the final exclusion’s visited-set hypothesis visible in the documentation and report.

The known certified counterexample to universal zero forcing remains valid. Explain that the new result separates satisfaction of those static constraints from this particular proposed actual-return realisation.

9. Evaluation boundary

No new stage evaluation is authorised.

Permitted:
- symbolic application of existing theorems, including named facts about earlier stages;
- abstract algebra and finite-type reasoning;
- the isolated list checks specified for O1;
- Lean compilation, proof checking and the registered verification pipeline;
- ordinary reductions required to check the authorised proofs.

Forbidden in all new modules, probes, scripts and scratch work:
- #eval or #reduce;
- new trajectory or itinerary calculations;
- new stage tables, symbols, visited sets, visit counts, exchange calculations or crossing counts obtained by reducing history-dependent definitions;
- numerical evaluation of stage13Alternative;
- forward or backward reconstruction;
- candidate enumeration or reachability search;
- index-shift controls that accidentally calculate another stage;
- Golly, CPU/GPU simulations, empirical runs or benchmarks;
- a nanoda audit, which would be a separate commission.

The registered verifier may recheck existing unchanged proofs. Describe that honestly; do not claim that no reduction or evaluation of any kind occurred.

Use reviewed criterion theorems where a definition would invoke a successor lap. Do not use a failed proof attempt or diagnostic probe to obtain forbidden values.

The flagged V₁₄ = V₁₃ and single-pass consequences are not required for this milestone; leave them out unless necessary for the commissioned proof.

10. Implementation and permitted changes

Prefer three additive modules:
- a general chronological-obstruction module;
- a stage-13 window module;
- an O1 and final-exclusion module.

Keep O1 and the final exclusion out of the dependencies of the window module.

Choose nonconflicting names after checking the relevant files. No existing definition or theorem statement may change.

Permitted existing-file changes:
- the append-only correction to the reachability-audit report;
- necessary imports in All.lean;
- minimal verifier integration and protection of the latest evidence archive;
- regeneration of the statement listing through the reviewed procedure.

Add a verbatim commission record, a concise correspondence report and a fresh evidence directory. Keep other process material in the authorised scratch area.

Do not broaden content searches into the closed Replay modules. Do not change toolchains or dependencies.

No sorry, admit, new axiom, native_decide or equivalent bypass.

11. Verification and report

Run the required repository checks using a fresh evidence destination. Preserve failed-run logs and report any reruns accurately.

Check:
- exact theorem statements and hypotheses;
- preservation of all prior signatures and kernel records;
- standard foundations only;
- the separation of the window proof from O1 and the final contradiction;
- absence of new history-dependent evaluation;
- preservation of frozen files, prior archives and author-owned material;
- the old audit report’s exact byte prefix.

Use proof-conformance checks against the commissioned statements. Do not treat a timeout or elaborator failure as a mathematical refutation.

The report should state:
- the general chronological theorem;
- the unconditional later-return exclusion;
- the conditional window lemma;
- the O1 witness and its three list-membership facts;
- the exact principal exclusion;
- which facts were already proved, which are newly formalised, and what remains open.

Keep the historical paper verdict C intact. Record that this new milestone closes its remaining obligation using the explicitly authorised comparison of reviewed lists.

If a proof fails, state the precise obstruction. Do not weaken a target, add its conclusion as a hypothesis, or expand the evaluation boundary silently.

12. Commit and stop

Make one local commit by explicit authorised paths after verification.

Do not push, tag, amend earlier commits, change GitHub’s default branch, delete retained scratch replicas or alter any frozen M6 file.

Stop after the report and commit. No further stage investigation, empirical run, residual-elimination claim, nanoda execution or Addendum 4.
