# Commission — bounded Lean milestone: corrections to the planar-enclosure report, then the finite-interval crossing-count identity (recorded verbatim)

Received 2026-11-14 00:56:46 GMT (the session transcript's stamp on the author's pasted message: 00:56:46.962Z). Recorded 2026-11-14 01:00:23 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before any Lean source or report was read for this milestone (only the header paragraphs of two earlier instruction records were looked at, for the format) and before any document or Lean file of the milestone was written. Its clock (`date -u`): at 00:57:08 its first reading; at 00:58:31 (the saved file's modification time) the commission was saved (184 lines, 11,501 bytes, sha256 `8bf1dfedbff1e37f033dfe96dabf017aa02a835150d7a70ab963cf50dbfb12aa`) and then compared by script with the session transcript's record of the paste (equal up to the final newline); at 00:59:11 its preflight read HEAD `cc3ce7ed9826fb6f0a9b1635bd84607d8fa929c3` on `lean/m6-planar-enclosure-2026-11-13`, repository root `/Users/liamwelsh/Claude/turmite-lean`, unfiltered working tree 17 untracked entries (the author's; 1,514 files with `-uall`) and no tracked change, 70 local branches, 4 tags, 4,837 tracked files, no upstream, and the absence of any branch matching `*flux*` and of the three new paths named in the commission's item 8; at 00:59:38 (the reading taken just after the command) the branch `lean/m6-finite-flux-2026-11-14` was created from that baseline, alone in its command. Everything below the rule is the commission exactly as pasted.

---

Begin a bounded Lean milestone: append the reviewed corrections to the planar-enclosure report, then formalise the finite-interval crossing-count identity and its corollaries.

Work in /Users/liamwelsh/Claude/turmite-lean from reviewed baseline:
cc3ce7ed9826fb6f0a9b1635bd84607d8fa929c3

Confirm HEAD, repository root and the unfiltered working tree. Preserve the author’s untracked material. Create a dedicated branch and record this commission verbatim with the clock before substantive work. Target Git operations explicitly at the repository.

Preserve frozen M6 files and every existing definition and theorem statement. Keep /Users/liamwelsh/Claude/vant-hunts and /Users/liamwelsh/Claude/Turmites untouched.

Lean proof development, compilation and the prescribed verification are authorised. No concrete trajectory or candidate evaluation, hand-tracing of the blank walk, empirical run, Golly run, synthetic trajectory, extraction, push, tag, amendment or Addendum 4 work is authorised. Abstract symbolic reasoning and finite case proofs about the definitions are authorised.

Respect tool refusals. Do not resubmit refused content under another filename or through another tool. Return the affected material and the refusal to the orchestrating session.

1. Append the corrections first.

Append one clearly labelled section to:
docs/m6_planar_enclosure_report.md

Preserve every existing byte. Address the following points explicitly:

(a) Distinguish the lap-orientation bit from natParity j in the last-contact formula. Give separate notation and explain how the existing passages should be read.

(b) Withdraw the claims that a state invariant cannot exclude a collision, that N1–N4 cannot imply the required conclusion, and that an exclusion necessarily requires an interval argument. What is established is that this report derives no collision contradiction; a class-level example satisfying the conditions does not establish impossibility of a stronger argument on R.

(c) Restrict the independence claim to the certificate-level algebraic conditions. The witness uses V ≡ true, hence infinite visitedness, and is not an actual blank return. It is not a counterexample to a consequence of the full hypotheses of blank_returns_classification, whose fields and visited sets come from actual blank histories. “The blank field with V ≡ true” must not be confused with the blank initial state with empty visitedness.

(d) At actual returns, both horizontal and vertical visited runs satisfy the balance condition. Reflection alone makes certain reflection-invariant vertical cases automatic; it does not justify the unqualified “row sums need not” sentence.

(e) The global corner-sum representation gives whole-row and whole-column balance. Balance on each separate visited run additionally uses zero crossing counts at its unvisited boundaries.

(f) Withdraw unsupported assertions that actual blank laps have both orientations, that the signed and unsigned counts necessarily differ, or that the unsigned count fails to be a potential on the blank history. Retain the proved signed identity and unsigned inequality with their exact scope; do not supply a concrete trajectory to settle the stronger assertions.

(g) Complete Lemma G’s finite-support argument. Below the support of f, horizontal edge equations force adjacent g-values to be negatives; g vanishes sufficiently far horizontally by its defining ray sum, so the entire lower tail vanishes.

(h) Define Φ_r consistently with the frontier report.

(i) Explain that full-field determination of the entire return index is already proved by blank_stage_field_injective. F1 contributes an explicit modulo-four formula. Its use of the full symbol field supplies no recovery theorem from the permitted M6 data.

(j) Correct the provenance wording: distinguish absence of tool-executed trajectory evaluation from the disclosed mental traces; record the failed read-only post-commit check and the disclosed report-length overrun. Do not amend the old commit or erase its wording.

Keep this appendix concise and factual. Do not add a new independence witness or formalise the existing class-level witness.

2. Fix the mathematical definitions and conventions.

Use the existing definitions unchanged:

σ_k := lapIter k blank
V_k := visitedIter k blank emptyVisited
t_k := countersIter k blank zeroCounters
n_k(c) := Σ_{m<k} visitCount (lapIter m blank) c

Define n_k using a finite sum over List.range, or an existing equivalent finite-list API.

Counters and visit counts are natural numbers. State alternating identities in Int with explicit casts. State their modulo-four consequences using a precise existing congruence or finite-symbol representation.

Use arbitrary integer coordinates, not just the nonnegative quadrant. Keep k = 0 and intervals of length zero in the principal algebraic statements.

No planar-enclosure, Jordan-curve, winding-number or potential formalisation is commissioned.

3. Prove the local identities.

Derive from the tile pairings and visitCount that, for each lap and cell, the north-plus-south gamma indicators equal visitCount, as do the east-plus-west indicators.

Using the existing counter recurrence and zero initial counters, prove:

n_k(c) = t_k(⟨c, north⟩) + t_k(⟨c, south⟩)
n_k(c) = t_k(⟨c, east⟩) + t_k(⟨c, west⟩)

Use the existing cross-consistency to identify the north edge of one cell with the south edge of its northern neighbour, and likewise horizontally.

Do not assume balance, a potential, equal labels, reflection or a later-stage H1 premise. General helper statements are welcome when they simplify the proof, but the commissioned blank-start conclusions must remain explicit.

4. Prove the finite-interval identity with both boundary terms.

For every k,L : Nat and j,y₀ : Int, let

S_a := ⟨(j, y₀ + a), south⟩,

with the natural-number offset cast to Int.

Prove exactly:

Σ_{a<L} (-1)^a · n_k(j, y₀+a)
  = t_k(S_0) - (-1)^L · t_k(S_L)

in Int, with counters and visit counts cast explicitly.

Prove the horizontal counterpart using west edges and increasing first coordinate.

Retain the upper boundary term in the principal theorem. The L = 0 statement must hold without a special assumption. Do not use a truncated natural subtraction or an exponent L−1 to obscure this case.

These are finite identities. No infinite-sum definition or tail-vanishing hypothesis belongs in the principal theorem.

5. Derive the corollaries from explicit boundary facts.

(a) Symbols modulo four.

Prove or reuse that σ_k(c) is n_k(c) reduced modulo four, from the blank base and lapSymbols recurrence.

Deduce the modulo-four finite-interval identities for the symbols, retaining both boundary counter terms.

(b) Unvisited boundaries.

Derive that if V_k(c) = false, every incident t_k counter is zero. Use the actual reviewed visitedness recurrence and cross-consistency; do not assume this as a new invariant.

(c) Half-column and half-row formulas.

When the upper boundary counter is zero, derive the one-boundary formula. Provide the corresponding unvisited-boundary version.

Derive existence of a sufficiently distant cutoff from the reviewed finiteness results for the blank history. Keep this existential support fact separate from the finite identity. Claim no uniform bound, state-computable cutoff or operational recovery procedure.

(d) Visited-run balance.

For a finite horizontal or vertical interval bounded by unvisited cells on both ends, derive that its alternating symbol sum is zero modulo four.

Restate this for each maximal visited run. Do not assume a row or column has only one run. The proof must use the two zero boundary counters, not merely whole-row or whole-column balance.

(e) Axis formula.

Use t_k(axisEdge) = k to derive the exact alternating-sum formula for accumulated lap visits on the upper half of column zero, with an explicit valid cutoff, and its modulo-four symbol corollary.

Include the zero-return case. This is an explicit formula using the full field, not a permitted-data determination theorem.

(f) Existing axis exclusions.

If this is a short corollary, derive the zero upper-half-column sum at nonzero even columns from the reviewed axis-counter theorem. Keep its hypotheses and origin exception exact. Do not broaden the milestone to new axis geometry.

6. Connect the statements to actual history.

Restate the counter and symbol conclusions at the actual return time through the existing W_returnTime identities, at the original blank start and the same absolute index k.

Do not silently identify an abstract lap quantity with a walker quantity. If n_k is described as the actual departure count, cite an existing exact identity or prove the required bridge.

Distinguish:
- the local and finite algebra, which need no new dynamical assumptions;
- the support and visited-boundary corollaries;
- the existing hypotheses used by the actual-history bridge.

Do not introduce determination, collision-freeness, equality of residual answers or authentic-state recovery as premises.

7. Verification and preservation.

Use a small additive set of modules under TurmiteLean/Parity.

Allowed changes to existing files:
- the append-only correction to the planar-enclosure report;
- imports in All.lean;
- the regenerated theorem-statement probe;
- minimal verifier registration and archive-protection additions required by the new modules and evidence.

Do not change any existing definition or theorem statement.

Before writing verification outputs, inventory and protect all existing evidence and scratch-proof archives, including docs/m6_collision_paper_scratch_archive/. Derive the current baseline counts from the repository rather than copying stale figures.

Follow the repository’s build and verification requirements. Use a fresh, absent evidence destination:
docs/m6_finite_flux_evidence/

Rehearse the verifier’s refusal cases on a scratch replica. Preserve all prior named signatures and kernel-audit records, with unchanged content and standard foundations only. Investigate unexpected dependency or equation records rather than relaxing the checks.

Reproduce the existing root verification outputs on a scratch copy and compare them with the preserved originals. Keep failed-attempt logs and report reruns honestly.

No sorry, admit, new axioms, native_decide or equivalent shortcuts.

8. Report, commit and stop.

Add:
- docs/m6_finite_flux_instruction_verbatim.md
- docs/m6_finite_flux_report.md
- docs/m6_finite_flux_evidence/

The report should state the exact finite identity, boundary conventions, corollaries, actual-history correspondence, assumptions and verification results. Explain that Theorem F is now formalised only to the extent actually proved.

Deferred:
- formalising planar potentials or Jordan theory;
- the class-level independence witness;
- q_H and its quadratic structure;
- deciding whether these constraints exclude a twin at an actual return;
- collision search, operational recovery, determination on R and residual elimination.

If a commissioned conclusion fails, report the precise obstruction; do not silently weaken it or replace it with an assumed property.

Verify the correction’s old-byte prefix, all protected archives and all prior signatures and records. Commit only authorised paths locally, without pushing, tagging or amending.

Stop after the verified hand-back. No empirical run, further milestone or Addendum 4.
