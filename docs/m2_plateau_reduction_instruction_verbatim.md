# Commission — append the three review corrections and formalise the plateau reduction in Lean (recorded verbatim)

Received 2026-11-25 19:31:58 GMT (the session transcript's stamp on the author's message: 19:31:58.946Z). The message consists of pasted text only, with no typed words: one text block of 11,442 characters, made of two blank lines, the harness's opening pasted-content tag, 272 lines of text, the closing tag and a final line break. The first and the last of the 272 lines are a code-fence line (three backticks): the author's text arrived inside a code fence. The 272 lines between the tags are reproduced below the rule, exactly as recorded and including the two fence lines (11,486 bytes with their final line break, sha256 `b96ede29070e1886d2fde01af77a7470a849bcfc575c25adaee8250423200aeb`); the harness's tags are not part of the text and are not reproduced. The session extracted the message by script from the session transcript's record; it did not retype it. Everything above the rule is the session's own header; everything below it is the instruction. Recorded 2026-11-25 19:37:22 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before any implementation: before any Lean file was added or changed, before the previous milestone's report was touched, before any Lean source was opened in this round, and before the brief for the subagent was written. What preceded this record is disclosed here. (1) The session's part so far. It orchestrated the previous milestone (the growth-clock integration), made its one commit `d63245ca9a05aa0c9576e9ae7a532f96d553237b` itself on the author's authorisation and handed back at 06:46:55 GMT today. It took no part in the independent Codex review that this commission reports and has seen none of its material; where the documents of this round repeat that review's results they repeat the author's statement of them. (2) Thought. On reading the commission the session planned the round: one subagent appends the corrections and writes the Lean modules and the documents; the session re-checks every result with its own commands and runs the focused nanoda audit. To be able to check the statements it worked through the commission's mathematics in outline — the run of returns between the tour that discovers cell m and the tour that discovers cell m+1, and the summation and absorption steps of the polynomial reduction; nothing of that outline was written to a file before this record. It noted one sentence of the commission that can be read two ways, section 4C's "It must assert no collision exists", and reads it narrowly: the conditional corollary is to assert neither that a collision exists nor that none exists. (3) Context. The session's context was last compacted at 07:42:33 GMT today (the stamp of the summary record), after the previous hand-back; it holds a summary of what came before and everything displayed to it since. With this commission the harness displayed to it the current index of the session's own notes, five of its own scratch files from the previous round and, as it does with every message, the project notes of the `Turmites` application tree; the session itself opened nothing in that tree. (4) Commands. Every shell command of the session since the message begins with a `cd` into this repository and names other locations by absolute path; none ran in, read from or wrote to the protected `Turmites` or `vant-hunts` trees. At 19:34:40 the first clock reading, with the state: HEAD `d63245ca9a05aa0c9576e9ae7a532f96d553237b`, the expected HEAD, on `lean/m2-growth-clock-integration-2026-11-24`; an unfiltered working tree of 17 untracked entries, all the author's (`backups/` and sixteen `docs/postrelease_*` entries; 1,514 files when listed one by one); 5,850 tracked files; the toolchain file reads `leanprover/lean4:v4.34.1`. Then: listings of the session's own scratch directory and of the repository's top level; readings of three of its own scripts from the previous round, of the header of the previous verbatim record and of the first 60 lines of the repository instructions `AGENTS.md` (99 lines, the sha256 recorded in the previous milestones' headers, `7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66`); the extraction described above; the first entry of the session's clock log (19:35:42); and the baseline lists, hashed between 19:35:48 and 19:35:56: the 5,850 tracked files; the 98 tracked directories under `docs`, with 5,214 tracked files; and the author's 1,514 untracked files, a list identical to the one taken before the previous milestone. This hashing reads the bytes of every tracked file and displays none. At 19:36:00 (the reflog's time) the branch `lean/m2-plateau-reduction-2026-11-25` was created from that baseline, alone in its command; the date in its name is the commission's and is the actual date. One further command confirmed the branch and the unchanged HEAD, found nothing staged, no tracked file differing from HEAD and no stash, counted 90 local branches and 4 tags, found no path under `docs` named after this commission, and read, from the session's own transcript record, the stamps of its compactions and of its messages of the day. No command of the session failed before this record. Everything below the rule is the commissioned text exactly as recorded.

---

```
Please undertake the next M2 milestone: append the three review corrections and formalise the plateau reduction in Lean.

This is a theorem-and-documentation commission. Preserve frozen M6 files. No new stage evaluation, empirical execution, trajectory search, Golly run or Addendum 4 work is authorised.

1. Baseline and protocol

Repository:
  /Users/liamwelsh/Claude/turmite-lean

Expected HEAD:
  d63245ca9a05aa0c9576e9ae7a532f96d553237b
  lean/m2-growth-clock-integration-2026-11-24

Pinned toolchain:
  leanprover/lean4:v4.34.1

Confirm HEAD, the unfiltered working tree and applicable repository instructions. Preserve all author changes and untracked material. If the baseline differs, inspect the difference read-only; do not reset or silently substitute a baseline.

Create:
  lean/m2-plateau-reduction-2026-11-25

Record this commission verbatim with an actual clock reading before implementation. Take the established preservation inventories.

The previous integration has now also received an independent Codex review: a fresh build of its 60-module closure, matching all 419 kernel-audit records, a byte-identical fresh export and successful nanoda checking of 3,766 declarations. That audit covers the integrated baseline, not the new results commissioned here.

2. Append the three corrections first

Append a labelled review-correction section to:
  docs/m2_growth_clock_integration_report.md

Preserve every existing byte as an exact prefix. Do not amend the preceding commit or rewrite its report.

Record these corrections:

(a) Logical implication

Withdraw the unqualified “Neither implies the other” concerning determination and polynomial growth.

Replace its mathematical claim with:
  “No implication in either direction is established by the reviewed results.”

Explain briefly that the exponential counting argument does not yield a polynomial bound, but this does not establish logical independence or exclude a different argument.

(b) Boundary conditions and exponents

The strict proposed inequality
  Z(n) < (8/3)·n·4^n
requires n ≥ 1. At n = 0, state Z(0) = 0 separately.

Make positive-rank and positive-return conditions explicit in the plateau correspondence. Require p ≥ 1 when absorbing the linear term of the crossing clock into a polynomial of degree p.

Distinguish an existential equivalence over polynomial exponents from an equivalence preserving the exponent of the plateau-duration bound. In particular, a bound O(m^q) on each plateau yields O(n^(q+1)) cumulative work by summation.

(c) Collision scope

Qualify the summary’s “every BlankReturnDataEq pair” as “every distinct odd collision pair,” matching the determination target and the body’s argument. The general equal-visited-set result may be stronger, but must carry its exact index hypotheses.

Attribute these corrections to the Codex review. They qualify paper statements; they do not repair a defect in the integrated Lean proofs.

3. Mathematical conventions

Reuse the existing definitions, unchanged:

- T i: physical time of blank LLRR return i.
- V_i: visitedIter i blank emptyVisited.
- A(t): area llrr t, the inclusive footprint.
- H4 m and H8 m: the existing first-discovery clocks.
- tour, start, finish, zeroGap, zeroWork and Z.

For each positive rank m, introduce suitable names for:

  a_m := tour (H4 m) + 1
  b_m := tour (H4 (m+1))
  D_m := sites llrr (H4 m)

Prove, rather than assume, the needed endpoint identities:
  finish (H4 m) = T a_m
  start (H4 (m+1)) = T b_m

The list D_m is a mathematical canonical presentation, not an additional M6 input or an executable construction from stored data.

Keep the inclusive footprint and strict visited history distinct. Use VisitedBridge.seen_at_return only with its positive-return hypothesis.

4. Formalise the plateau correspondence

Prove the following content with explicit quantifiers.

A. Canonical footprint

For m ≥ 1:
- D_m is duplicate-free;
- D_m has length m;
- membership is the inclusive footprint at H4 m.

Derive the set equalities needed below from monotonicity and exact finite cardinalities. Equality of cardinalities alone must not be treated as equality of arbitrary sets.

B. Exact interval of positive returns

For m ≥ 1 and i > 0, prove the equivalence between:

  a_m ≤ i ∧ i ≤ b_m;

  A(T i) = m;

  ∀ x, V_i x = true ↔ x ∈ D_m.

Equivalent packaging is acceptable, but retain all three conclusions.

Handle explicitly:
- a_m > b_m: the interval of such returns is empty;
- a_m = b_m: it contains one return and contributes zero duration;
- a_m < b_m: a genuine interval between distinct returns.

Do not infer that zeroGap m = 0 means the return interval is empty. Natural subtraction and the singleton case must be handled correctly.

C. Every equal-visited pair is contained in one plateau

For arbitrary i < j with V_i = V_j, derive 0 < i using the existing library theorem; do not add it as an unnecessary assumption.

Using m = A(T i), derive:
- m ≥ 1 and A(T j) = m;
- both returns lie in the same interval [a_m,b_m];
- D_m presents their common stored visited set;
- T j − T i ≤ zeroGap m.

Give the conditional corollary for distinct odd returns satisfying BlankReturnDataEq. It must assert no collision exists and must neither prove nor refute determination.

5. Formalise the unconditional exponential bounds

Use the reviewed equal_visited_returns_duration_lt and the integrated clock results.

Required conclusions:

- For m ≥ 1:
    zeroGap m < 2*m*4^m.

- Z 0 = 0, and for n ≥ 1 the division-free integer form:
    3*Z n < 8*n*4^n.

- For all n, including zero:
    H4 (n+1) ≤ H8 (n+1) ≤ 4*n*4^n.

- For every physical time t:
    t < 4*A(t)*4^(A(t)).

Keep every endpoint and initial case explicit. In particular, justify the carrier used before a first hit and the conversion from the strict prefix bound to the non-strict first-hit bound.

The logarithmic interpretation may be explained in the report as a mathematical consequence. Do not add a real-analysis dependency merely to express logarithms.

These are bounds on actual durations or discovery times, as stated. Do not confuse them with the older bounded-representative theorem.

6. Formalise the polynomial reduction

Use natural-number constants and exponents. Work with exponents at least one and positive constants. State the predicates transparently; do not build the desired equivalence into their definitions.

Suggested predicates:

EqualVisitedBound q:
  there exists C > 0 such that, for all i < j with V_i = V_j,
  and every duplicate-free list D exactly presenting V_i,
    T j − T i ≤ C * D.length^q.

GapBound q:
  there exists C > 0 such that, for every m ≥ 1,
    zeroGap m ≤ C*m^q.

ZeroWorkBound p:
  there exists B > 0 such that, for every n,
    Z n ≤ B*n^p.

TimeAreaBound p:
  there exists K > 0 such that, for every t,
    t ≤ K*A(t)^p.

Names may differ; semantics may not be silently weakened.

Prove:

A. For q ≥ 1:
   EqualVisitedBound q ↔ GapBound q.

B. For q ≥ 1:
   GapBound q → ZeroWorkBound (q+1).

C. For p ≥ 1:
   ZeroWorkBound p → GapBound p.

D. For p ≥ 1:
   ZeroWorkBound p ↔ TimeAreaBound p.

E. Consequently, the existential properties
   ∃ q ≥ 1, EqualVisitedBound q,
   ∃ p ≥ 1, ZeroWorkBound p,
   ∃ p ≥ 1, TimeAreaBound p
   are equivalent.

Track constants and exponent changes in the proofs and correspondence table. Different directions may produce different constants.

TimeAreaBound expresses a positive-power lower bound on visited area. It is not an exact growth law, a two-sided Θ statement or the conjectured 7/12 exponent.

No predicate above is to be proved true in this milestone. The new results establish reductions between open properties.

The optional tour-count and return-index forms from the paper report, PE and ML, are outside scope. Do not import M5-only machinery to add them.

7. Implementation boundaries

Prefer a small additive set of modules under TurmiteLean/Highways, with clear separation between:
- plateau geometry and visitedness;
- exponential bounds;
- polynomial equivalences.

Use the integrated M2 sources and existing library. No further M5 fetch or build should be necessary.

Do not change an existing mathematical definition or theorem statement. Make only necessary additive import, verifier, audit-root and statement-generator changes. Ensure the verifier actually builds and audits the new roots.

Do not introduce:
- determination or injectivity as a hidden premise;
- an oracle returning history, counters, an index or a trajectory;
- an authenticity, plateau-existence or endpoint-equality assumption that should be derived;
- a uniform polynomial bound disguised as a helper hypothesis.

If a target cannot be proved as stated, identify the precise gap and any proposed repair. Do not silently weaken it.

8. Verification and preservation

Use the pinned toolchain. No sorry, admit, new axiom, native_decide or equivalent shortcut.

Run the established repository verification with a fresh evidence destination and appropriate archive protection/refusal checks. Preserve every prior Parity signature and kernel record, and every prior growth-clock signature and kernel record.

Run a focused fresh nanoda audit of the new declarations and their complete mathematical dependency closure. Check root coverage, source/export correspondence, allowed axioms and any excluded compiler helpers explicitly. Distinguish inherited checks from those reproduced now.

On the M2, use one resource-intensive process at a time at low priority.

Permitted:
- symbolic proofs, including initial-state and zero-rank cases;
- proof checking of existing library modules;
- finite arithmetic and list reasoning needed for the general theorems;
- abstract conformance checks and appropriate negative controls.

Not permitted:
- new concrete positive-stage or tour calculations, including in probes or negative controls;
- #eval or #reduce of the trajectory;
- new finite trajectory certificates;
- simulation, enumeration, Golly, empirical measurements or ledger regeneration.

Keep frozen M6 documents, plans, tools, runs, transcripts, hash lists and prior evidence archives byte-identical. Preserve the author’s material. Both reference trees and the M5 remain read-only.

If the harness blocks an action, use its normal approval mechanism; do not evade a refusal through another agent, tool or permission change.

9. Deliverables and stop line

Produce:
- the append-only correction;
- the additive Lean modules;
- a theorem correspondence table with exact assumptions and exponent changes;
- fresh verification and nanoda evidence;
- a concise report and completion record;
- this commission verbatim.

The report must distinguish:
- the newly proved plateau reduction;
- inherited clock and duration results;
- the still-open polynomial bound;
- the unchanged determination question.

Check the old report’s exact byte prefix and all preservation inventories. Make one local commit using explicit authorised paths, then verify its parent and contents. Do not push, tag, amend earlier commits or change the default branch.

Lead the hand-back with what was proved, any target not achieved, the zero/empty/singleton cases, the exponent losses, verification reproduced and remaining limitations.

Stop after this milestone. Do not begin proving the open polynomial bound, new stage evaluation, empirical work or Addendum 4.
```
