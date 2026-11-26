# Commission — formalise plateau end-strip separation and infinitely many isolated odd returns (recorded verbatim)

Received 2026-11-26 20:37:10 GMT (the session record's stamp on the author's message: 20:37:10.433Z). The message consists of pasted text only, with no typed words: one text block of 13,269 characters, made of two line breaks, the harness's opening pasted-content tag, 300 lines of text, the closing tag and a final line break; it has no code fence. The 300 lines between the tags are reproduced below the rule, exactly as recorded (13,278 bytes with their final line break, sha256 `b6e14fa858a43cdd58d6675e1fecaa87fca1993f2a04e2cd977a4a01079a5ed9`); the harness's tags are not part of the text and are not reproduced. The session extracted the message by script from its own session record; it did not retype it. Everything above the rule is the session's own header; everything below it is the instruction. Recorded 2026-11-26 20:40:34 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before the work: before any report was touched, before any Lean source, theorem statement or review file was opened in this round, and before the brief for the subagent was written. What preceded this record is disclosed here. (1) The session's part so far. It orchestrated the previous milestone (the paper audit of return-data separation within a plateau, commit `fa03343ad3e7857ca905dfbb0b0a23345d064240`, made by its subagent on its go-ahead) and handed back at 01:52:01 GMT today (the session record's stamp of that message). It took no part in the Codex review of that milestone which this commission reports and had seen none of its material when this record was written. (2) Thought. On reading the commission the session planned the round: the two append-only corrections first; then the Lean formalisation by one new subagent against target statements that the session fixes before the brief; a verifier stage of its own for the new modules; a focused nanoda audit; one local commit. The session checked the paper argument for Theorem E in the previous milestone and expects the formalisation to follow it; it has not yet fixed any target statement. (3) Context. The session's context was last compacted at 02:47:29 GMT today (the stamp of the summary record), after the previous hand-back; it holds a summary of what came before and what has been displayed to it since. With this commission the harness displayed to it, as with every message, the index of the session's own notes and the project notes of the `Turmites` application tree, an environment block that names this repository as the working directory and the `vant-hunts` folder as an additional one, and the texts of three files of the previous milestone that the session had read before that compaction (two in its evidence folder and one scratch original); the session itself opened nothing in the `Turmites` or `vant-hunts` trees. (4) Commands. Every shell command of the session since the message begins with a `cd` into this repository and names other locations by absolute path; none ran in, read from or wrote to the `Turmites` or `vant-hunts` trees. At 20:37:29 the first clock reading, in a command that listed the headings of the session's own notes; the session then re-read three parts of those notes (their first sixty lines and the sections on the two previous commissions), listed its scratch folders of the previous rounds and displayed six of its own scripts and templates there. At 20:38:18 the state: HEAD `fa03343ad3e7857ca905dfbb0b0a23345d064240`, the expected baseline, on `docs/m2-plateau-separation-audit-2026-11-25`; an unfiltered working tree of 17 untracked entries, all the author's (`backups/` and sixteen `docs/postrelease_*` entries; 1,514 files when listed one by one); nothing staged; no tracked file differing from HEAD; 6,099 tracked files; the toolchain file reads `leanprover/lean4:v4.34.1`. In the same command the extraction described above. The session then made its scratch folder for this round, with adapted copies of its clock and baseline scripts. Then the first entry of the session's clock log (20:38:43) and the baseline lists, hashed between 20:38:43 and 20:38:51: the 6,099 tracked files; the 100 tracked directories under `docs`, with 5,452 tracked files; and the author's 1,514 untracked files, a list identical to the one taken before the previous milestone. This hashing reads the bytes of every tracked file and displays none. At 20:38:55 (the reflog's time) the branch `lean/m2-plateau-end-strip-2026-11-26` was created from that baseline, alone in its command; the date in its name is the commission's and is the actual date. One further command (clock reading 20:39:08) read, from the session's own record, the stamps of its compactions and of its messages of the day, confirmed the branch, counted 92 local branches, 4 tags and no stash, found the repository instructions `AGENTS.md` with the sha256 recorded at the previous commission (`7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66`), and listed the names and sizes of the three files in the review folder that the commission names (`RESULT.json`, 2,924 bytes; `citation-checks.json`, 13,922 bytes; `preservation.json`, 626 bytes; nothing in it was opened). One part of that command failed: a shell pattern for paths with this commission's stem matched nothing, and the shell stopped that listing with "no matches found", so two further names in the same listing were not checked by it. The next command (clock reading 20:39:24) made the check without a pattern: no name in `docs` contains `m2_plateau_end_strip`, and neither `TurmiteLean/Highways/PlateauSeparation` nor `scripts/plateau_separation` exists; it also listed the file names in `TurmiteLean/Highways`, `TurmiteLean/Highways/Plateau`, `scripts` and `scripts/plateau` (names only; no file was opened). No other command of the session failed before this record. Everything below the rule is the commissioned text exactly as recorded.

---

Commission: formalise plateau end-strip separation and infinitely many isolated odd returns

Work in /Users/liamwelsh/Claude/turmite-lean on the M2 MacBook Air.

Expected baseline:
fa03343ad3e7857ca905dfbb0b0a23345d064240
docs/m2-plateau-separation-audit-2026-11-25

The paper audit established a supported route to Theorem E: equal data imply a three-lap field-toggle relation and four-lap equality of visited sets; a collision too near the end of its plateau then contradicts the plateau correspondence.

Formalise that argument, its global odd-return isolation corollary, and the infinitude consequence. First append the two review corrections below.

This commission does not ask you to prove determination on R. It authorises no new concrete-stage evaluation, empirical run or Addendum 4.

1. Baseline, branch and preservation

Confirm HEAD and the unfiltered working tree. Preserve all pre-existing work and untracked material. If HEAD differs from the expected baseline, report the discrepancy without resetting or overwriting anything.

Create:
lean/m2-plateau-end-strip-2026-11-26

Record this commission verbatim with a clock reading before implementation.

Preserve byte for byte:
- frozen M6 documents, plan, validator, outputs, transcripts and hashes;
- all existing Lean sources, definitions and theorem statements;
- all existing evidence archives;
- toolchain and dependency files.

Do not contact the M5, fetch sources, access the vant-hunts or Turmites reference trees, push, tag, amend earlier commits or change GitHub settings.

Authorised existing-file changes:
- append-only correction to
  /Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_separation_audit_report.md
- additive integration in
  /Users/liamwelsh/Claude/turmite-lean/scripts/verify_parity.sh

Use new modules under:
  /Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauSeparation/

Use a separate namespace and audit stage so the existing Parity, growth-clock and plateau outputs remain unchanged. New audit scripts may go under:
  /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_separation/

Use new report, instruction and evidence paths under docs with the stem m2_plateau_end_strip. Do not duplicate historical archives.

2. Append the two review corrections first

(a) Observability hypotheses.

The sentence in section 3, currently line 69, saying that for k ≥ i+3 no field observes the witness does not follow from that inequality alone. It has not thereby excluded membership in Π_i.

Qualify the conclusion by the assumed record equality and the derived avoidance of the effective parity domain. Make explicit that the observation table is sequential: statements about F1 and later fields use agreement of the preceding fields where required.

Distinguish:
- a sufficient condition locating an observable witness;
- a necessary restriction derived under assumed equal records;
- a claim that a witness cannot be observable.

Do not claim the inequality k ≥ i+3 alone proves the last of these.

(b) Impossibility wording.

Withdraw the sentence in section 5, currently line 89:

“Its conclusion is the negation of record equality, so no argument from the data can supply it.”

Replace its mathematical claim with:

“No reviewed argument derives this conclusion from the available dynamical hypotheses.”

Equivalence to the desired record inequality does not establish impossibility of a future proof. Static certified alternatives do not settle actual-history reachability.

State that neither correction affects the paper proof of Theorem E.

Record the Codex review accurately: it re-derived the paper argument, including the infinitude sketch, against the repository; checked preservation and 112 tagged quotations; and ran no compiler, verifier, nanoda or trajectory execution.

Its review record is available read-only at:
/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/plateau-separation-fa03343a-20261126/RESULT.json

Distinguish reading that record from reproducing its checks.

3. Fixed mathematical objects

Reuse all existing definitions unchanged:

σ_i = lapIter i blank
V_i = visitedIter i blank emptyVisited

a_m = Plateau.firstReturn m
b_m = Plateau.lastReturn m
D_m = Plateau.footprint m

BlankReturnDataEq is the existing equality of visited sets, complete rotor fields and complete stored records.

Read the actual theorem statements and directly needed proofs. Do not rely on report summaries where a repository declaration exists.

Do not import a scratch-only result as an established theorem.

4. Formalise the finite shadow

Starting from odd indices i and j with BlankReturnDataEq i j, use the existing actual-return classification to define the actual label difference δ and its existing changeMask M.

Derive, rather than assume:
- δ is admissible;
- σ_j = toggleOn σ_i M;
- M is disjoint from the origin-curve cells at i and i+1;
- M avoids the companion cells of lap i+1;
- by gammaCell_lap_confined, M is also disjoint from the origin-curve cells at i+2.

Then prove:

Field relation:
  for every k ≤ 3,
  lapIter (j+k) blank =
    toggleOn (lapIter (i+k) blank) M.

Visited-set relation:
  for every k ≤ 4,
  visitedIter (j+k) blank emptyVisited =
    visitedIter (i+k) blank emptyVisited.

Use lapSymbols_toggleOn, visitCount_toggleOn, lapIter_succ', visitedIter_succ' and the definition of lapVisited.

The distinction between the bounds is essential:
- the field-toggle relation reaches offset 3;
- its equality of visit counts gives visited-set equality through offset 4;
- no field-toggle relation at offset 4 is claimed.

The shadow should require no order between i and j: the classification allows i=j. Do not introduce shifted-record equality, correctness of external answers, persistence of components, or disjointness from an additional origin curve as assumptions.

Keep the helper that proves the shadow separate from the plateau geometry.

5. Endpoint parity and Theorem E

For every m > 0, prove:
- firstReturn m is odd;
- lastReturn m is even;
- firstReturn m ≠ lastReturn m;
- a nonempty plateau interval is therefore a proper interval.

Derive these from discovery_tour_even at m and m+1. Do not evaluate a discovery time or return.

Prove the following theorem, with these hypotheses and conclusion, using the appropriate existing namespace openings:

theorem end_strip_records_ne
    (m i j : Nat)
    (pos : 0 < m)
    (hi : i % 2 = 1)
    (hj : j % 2 = 1)
    (hij : i < j)
    (lo : firstReturn m ≤ i)
    (up : j ≤ lastReturn m)
    (strip : lastReturn m < j + 4)
    (hrot : ∀ x,
      rotorOf (lapIter j blank x) =
      rotorOf (lapIter i blank x)) :
    stageRecord (lapIter i blank)
      (visitedIter i blank emptyVisited) ≠
    stageRecord (lapIter j blank)
      (visitedIter j blank emptyVisited)

Required proof route:
- Assume the records equal.
- Derive positivity and common visitedness from plateau membership.
- Obtain BlankReturnDataEq i j.
- Let q = lastReturn m + 1 − j.
- Derive 1 ≤ q ≤ 4 and j+q = lastReturn m+1.
- Derive that i+q lies inside the same plateau.
- Use the visited-set shadow at q.
- Apply the converse plateau correspondence to put j+q inside that plateau, contradicting its index.

No observability premise is permitted.

Also prove the equivalent collision-margin consequence:
  a collision in the plateau has j+4 ≤ lastReturn m,
and its odd/even consequence:
  j ≤ lastReturn m−5.

Handle natural subtraction and positivity explicitly.

6. Global isolation of the terminal odd returns

Prove that an odd return k in the end strip is isolated among ALL odd blank returns:

If
  m > 0,
  firstReturn m ≤ k ≤ lastReturn m,
  k % 2 = 1,
  lastReturn m < k+4,

then for every odd l,
  BlankReturnDataEq k l → l = k.

This must cover both l<k and k<l. It must not merely exclude later matches or matches already assumed to be in the same plateau.

Derive that any competing odd return with equal data belongs to the same plateau, using the existing correspondence and equality of visited sets.

Then give explicit corollaries for:
- k = lastReturn m−1;
- k = lastReturn m−3;

with membership in the plateau stated wherever needed. The second index need not belong to a short plateau.

Do not claim isolation from even returns unless separately proved; that is not required.

7. Infinitely many isolated odd returns

Complete Appendix A.8’s sketch in Lean.

Derive:
- H4 is unbounded on positive ranks, from rank_rises;
- m ↦ tour(H4 m) is nondecreasing and unbounded;
- it consequently has arbitrarily late strict increases;
- these increases give arbitrarily late nonempty plateaus;
- their terminal odd returns are isolated by section 6.

The main conclusion should have the following explicit unbounded form, or a proved equivalent:

For every N : Nat, there exists k : Nat such that
  N < k,
  k % 2 = 1,
  and for every l : Nat,
    l % 2 = 1 →
    BlankReturnDataEq k l →
    l = k.

Do not assume infinitely many nonempty plateaus or isolated returns as a hypothesis.

Track the distinction between an unbounded rank, an unbounded discovery-tour index and an unbounded isolated return index. Derive each transition.

This is a partial injectivity theorem. It establishes neither universal determination nor an operational method for recognising an end-strip input.

Leave the separate ZeroWorkBound 0 corollary and sharper scratch-only collision-gap bounds outside this milestone.

8. No propagation assumption

Do not assume:
- BlankReturnDataEq (i+2) (j+2) follows from BlankReturnDataEq i j;
- equality of shifted complete records;
- every collision slides forward;
- the original mask remains disjoint from every later origin curve;
- component persistence through the plateau;
- a polynomial duration bound.

An indefinite slide would import the unresolved determination problem into the proof. The finite shadow is all that this commission requires.

9. Verification on the M2

Use the pinned Lean 4.34.1 and existing reviewed tools. No toolchain or dependency update.

Compile and verify the new modules with the repository’s required checks, using fresh evidence destinations. Add a separate statement listing and a kernel dependency audit by defining module, including private and generated constants.

Preserve the previous evidence outputs byte for byte:
- Parity: 6,602 named signatures and 11,354 kernel records;
- growth clock: 88 signatures and 419 records;
- plateau reduction: 62 signatures and 106 records.

Check the actual files, not merely their counts.

Run a focused nanoda audit of every new safe declaration and its dependency closure from an isolated snapshot built from the final sources. Use the existing pinned exporter and checker, the established standard-axiom policy, conservative M2 resources and serial compilation. Do not rerun the entire historical audit unnecessarily.

Require:
- exact coverage of new declarations;
- agreement between the defining-module audit and export roots;
- no silently omitted compiler helpers;
- meaningful positive and negative checker controls;
- source and export hashes binding the evidence to the final files.

Controls must not calculate additional concrete stages or depend on timeouts as their intended failure.

No sorry, admit, new axiom, unsafe proof shortcut or native_decide. Symbolic induction, arithmetic, and case analysis on the bounded OFFSET are allowed. An offset k=0,1,2,3,4 applied at variable i is not permission to calculate a concrete blank stage.

Recompiling previously reviewed proofs is permitted. No new module, probe or scratch calculation may construct or evaluate an additional concrete stage. No simulation, replay experiment, Golly run, trajectory enumeration, benchmark or empirical measurement.

If verification finds a genuine problem, resolve it within scope and record the failure. Do not weaken a target or its hypotheses silently.

10. Report and completion

Produce a concise correspondence report stating:
- the exact shadow bounds and why visitedness extends one step further;
- all hypotheses of end_strip_records_ne;
- the global quantifiers of the isolation theorem;
- the full dependency chain for infinitude;
- inherited results versus newly kernel-checked results;
- verification reproduced versus evidence merely read;
- remaining limitations.

State plainly:
- infinitely many isolated odd returns does not mean every odd return is isolated;
- no density or frequency estimate is proved;
- no algorithm for identifying such returns from permitted input is supplied;
- determination on R remains neither proved nor refuted.

Verify the old report remains an exact byte prefix and all other existing files, apart from the authorised verifier integration, are unchanged. Preserve the author’s untracked material.

Make one local commit by explicit paths. Do not push, tag, amend or change the default branch.

Proceed with routine authorised work without intermediate approval requests. If a tool refusal prevents an action, preserve the prepared result and report the refusal without bypassing it.

Stop after the verified milestone and report. No further stage evaluation, empirical run, residual-elimination programme or Addendum 4.
