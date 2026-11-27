# Commission — paper-only audit of first contact and shadow breakdown inside a plateau (recorded verbatim)

Received 2026-11-27 08:30:46 GMT (the session record's stamp on the author's message: 08:30:46.263Z). The message consists of pasted text only, with no typed words. The 287 lines between the harness's pasted-content tags are reproduced below the rule exactly as recorded (13,741 bytes with their final line break, sha256 `dc66eebf7d5315a37e3f8d872f9a53dd9802b1a0b1a1aedc866461c30d983d05`); the tags themselves are not part of the text and are not reproduced. Lines 1 and 2 of the pasted text are a short note ending "Paste this into Claude Code:", line 3 is blank, line 4 opens a code fence and line 287 closes it; the commission proper is the fenced text, lines 5 to 286. The orchestrating session (Claude Fable 5.2) extracted the text by script from its own session record; it did not retype it. Everything above the rule is the session's own header; everything below it is the pasted text.

Recorded 2026-11-27 08:33:46 GMT by the orchestrating session, before substantive work: before any report was touched, before any Lean source or review file was opened in this round, and before the brief for the subagent was written. What preceded this record: at 08:31:16 GMT the session displayed HEAD `52d93f1125c85f27e32f61ad458ce6b32f2f0d89` on `lean/m2-plateau-end-strip-2026-11-26`, the expected baseline, and the unfiltered working tree (17 untracked entries, all the author's: `backups/` and sixteen `docs/postrelease_*` entries; nothing staged, no tracked file changed); between 08:32:42 and 08:32:50 it hashed the 6,349 tracked files, the 5,694 tracked files in the 101 directories under `docs`, and the author's 1,514 untracked files (the same list as before the previous milestone); at 08:32:55 (the reflog's time) it created the branch `docs/m2-plateau-first-contact-audit-2026-11-27` from that baseline, alone in its command; it then listed, without opening any, the names and sizes of the files in the review folder that the commission names, and found no name in `docs` with this commission's stem. It also re-read the part of its own notes on the previous paper milestone and displayed five of its own scratch files (four scripts and a template). One scratch command of the session failed before this record (a display option that the system's `cat` does not have) and was repeated without it. The session orchestrated the previous milestone (commit `52d93f1125c85f27e32f61ad458ce6b32f2f0d89`) and took no part in the Codex review that this commission reports.

---

The next milestone should test the first singly passed mask cell: a double pass may preserve the toggle relation. That gives a precise way to study where the finite shadow stops, without assuming that collisions propagate.
Paste this into Claude Code:

```
Commission: paper-only audit of first contact and shadow breakdown inside a plateau

Work in /Users/liamwelsh/Claude/turmite-lean on the M2 MacBook Air.

Expected baseline:
52d93f1125c85f27e32f61ad458ce6b32f2f0d89
lean/m2-plateau-end-strip-2026-11-26

Investigate the remaining interior-collision problem by analysing the first singly passed cell of the actual difference mask.

This is a paper-only milestone. Append the two small review clarifications first, then investigate the mathematics. Do not implement Lean proofs, evaluate stages, run experiments or begin Addendum 4.

1. Baseline, preservation and authorised changes

Confirm HEAD and the unfiltered working tree. Preserve all pre-existing work and untracked material. If HEAD differs, report the discrepancy without resetting, switching away from uncommitted work or overwriting anything.

Create a dedicated branch:
docs/m2-plateau-first-contact-audit-2026-11-27

Record this commission verbatim with a clock reading before substantive work.

Preserve byte for byte:
- frozen M6 documents, plan, validator, outputs, transcripts and hashes;
- all existing Lean sources, definitions and theorem statements;
- all existing evidence archives;
- verification scripts, toolchain and dependency files.

The only authorised modification to an existing repository file is an append-only clarification to:
docs/m2_plateau_end_strip_report.md

New files may be:
- docs/m2_plateau_first_contact_instruction_verbatim.md
- docs/m2_plateau_first_contact_report.md
- a compact evidence directory with that stem, if needed for preservation and citation checks.

Do not copy historical archives into the new evidence directory.

Do not contact the M5, fetch sources, access the vant-hunts or Turmites reference trees, push, tag, amend earlier commits or change GitHub settings.

Read the relevant repository instructions. Use targeted reads of the reviewed sources and directly needed dependencies; do not reopen closed Replay or empirical packages.

2. Append the two review clarifications

(a) The index b_m − 3 is the second-last odd return of a plateau when it belongs to that plateau. The names third_last_odd_return_mem and third_last_odd_return_isolated, and the latter’s docstring, are misleading. Their explicit mathematical statements are correct.

Record this clarification without renaming declarations or editing Lean sources.

(b) Qualify “no target was weakened”: tour_H4_mono is restricted to positive ranks, as already disclosed in section 6. That restriction suffices for every principal conclusion. Distinguish the exact fixed propositions from the original commission’s unrestricted wording for this intermediate step.

Do not reopen the completed proofs to remove an unused binder or prove an unnecessary rank-zero case.

Briefly record the Codex review:
- all three new modules were reviewed against the actual definitions;
- a fresh isolated build compiled 173 modules;
- the regenerated audit matched all 101 new kernel records;
- a fresh export was byte-identical;
- nanoda independently checked 3,795 declarations without error;
- seven prior verification outputs were unchanged;
- the full repository verifier and refusal rehearsal were read as evidence, not rerun by Codex.

The review record is available read-only at:
/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/plateau-end-strip-52d93f11-20261127/RESULT.json

Distinguish reading that record from reproducing its checks.

3. Mathematical starting point

Use the existing definitions unchanged:

σ_r = lapIter r Parity.blank
V_r = visitedIter r Parity.blank emptyVisited
a_m = Plateau.firstReturn m
b_m = Plateau.lastReturn m
D_m = Plateau.footprint m

Take odd i < j with BlankReturnDataEq i j.

Use the reviewed:
δ = PlateauSeparation.labelDifference i j
M = PlateauSeparation.returnMask i j

Derive the common positive plateau rank from the existing theorem; do not assume additional information about its geometry.

The reviewed results give:
- σ_j = toggleOn σ_i M;
- admissibility of the actual label difference at i;
- M avoids the origin curves at i, i+1 and i+2;
- the field shadow through offset 3;
- equal visited sets through offset 4;
- j+5 ≤ b_m;
- globally isolated terminal odd returns and infinitely many isolated odd returns.

None gives equality of shifted records or indefinite propagation.

Read the actual declarations in:
- Highways/PlateauSeparation/Shadow.lean
- Highways/PlateauSeparation/EndStrip.lean
- Highways/PlateauSeparation/Infinitude.lean
- Parity/ComponentToggle.lean
- Parity/Lap.lean
- Parity/ReturnSeparation.lean
- Parity/ReflectionReturns.lean
- the directly needed plateau and interval-update modules.

Reports may guide discovery, but distinguish kernel-checked results, earlier paper deductions and new deductions.

4. First determine the exact local obstruction

Do not identify “first contact” automatically with failure of the field-toggle relation.

For an arbitrary field σ and cell mask M, inspect the existing definitions of flip0, increment, visitCount and lapSymbols. Establish on paper the exact pointwise behaviour for visit counts 0, 1 and 2.

In particular, test these candidate statements rather than assuming them:

A. The lap commutes with the fixed toggle exactly when no mask cell is singly passed:
   lapSymbols (toggleOn σ M) = toggleOn (lapSymbols σ) M
   iff
   ∀ x, M x → visitCount σ x ≠ 1.

B. The rotor fields after the two laps differ at exactly the singly passed mask cells:
   rotorOf (lapSymbols (toggleOn σ M) x)
     ≠ rotorOf (lapSymbols σ x)
   iff
   M x ∧ visitCount σ x = 1.

Check every case and all required hypotheses. If either formula is wrong, state the corrected formula and show where the proposed one fails.

Finite algebraic case analysis on a generic four-valued symbol and counts 0, 1 and 2 is authorised. It is not permission to calculate any blank-history stage or construct a synthetic lattice trajectory.

Explain whether a double pass preserves the fixed-toggle relation even though it can change the tiling and component structure.

5. A shadow stopped at the first single pass

Separate:

- first geometric contact: a mask cell has positive visit count;
- first single-pass contact: a mask cell has visit count exactly 1.

Determine which event controls field-shadow breakdown.

Under the hypothetical actual collision, derive M ≠ ∅ from the reviewed actual-return non-repetition/injectivity results.

Then investigate the existence of a single-pass contact before j. Use the actual interval updates and endpoint parity difference, not an assumption that every mask cell must eventually be reached. Account explicitly for double passes.

If existence follows, let τ be the least nonnegative offset such that:
   ∃ x, M x ∧ visitCount σ_(i+τ) x = 1.

Prove or precisely correct the following proposed stopped-shadow conclusions:

- 3 ≤ τ;
- i+τ < j;
- for every k ≤ τ:
    σ_(j+k) = toggleOn σ_(i+k) M;
- the corresponding visit-count functions agree for k ≤ τ;
- V_(j+k) = V_(i+k) for k ≤ τ+1;
- at offset τ+1 the rotor discrepancy is exactly the nonempty set of singly passed mask cells at offset τ.

Give the symbolic induction and its invariant. Do not infer admissibility of the original δ at later stages merely because the same cell mask still relates the fields.

Distinguish the fixed cell mask from:
- its original component representation;
- later curve components;
- later actual certificate-label differences.

No component-persistence claim is allowed without a separate proof.

6. Use the plateau boundary

Combine the stopped shadow with plateau_correspondence, in the same disciplined way as the reviewed end-strip proof.

Investigate whether it yields:
   j+τ+1 ≤ b_m.

The proposed route is to set q = b_m+1−j. If q ≤ τ+1, the visited-set shadow would place j+q outside and inside the same plateau. Check positivity, both membership directions and every inequality.

Together with i+τ<j, this would localise the first single-pass contact both:
- before the lower segment reaches the original upper return;
- before the upper segment reaches the plateau boundary.

State any resulting refinement of the existing margin, and identify when it gives information beyond j+5≤b_m.

Do not confuse this conditional contact bound with:
- an effective way to calculate τ from permitted data;
- a uniform bound on τ;
- a contradiction to the existence of a collision.

7. Does the first single pass give a new reachability obstruction?

This is the central research question.

Analyse the exact first-break event using:
- the actual-history interval identities;
- the common finite visited plateau;
- the original admissible change and its derived zero sets;
- reflection and mirror-line constraints where applicable;
- the reviewed confinement and exchange rules.

Test whether these force a restriction beyond the existing certificate equations, interval parity constraints and stopped-shadow identities.

In particular, distinguish carefully:

(a) a cell becoming observable in a later record;
(b) that cell belonging to the original record’s effective parity domain;
(c) the later pair having different rotor fields;
(d) the original pair having different permitted data.

None implies another merely by its wording. A difference at shifted times does not contradict equality at i and j.

Do not assume:
- equality of shifted complete records;
- that a collision slides forward;
- that all intermediate rotor fields agree;
- that no mask cell is doubly passed;
- that components persist throughout the plateau;
- that first contact is itself forbidden;
- that a static certified alternative is reachable.

If a proposed obstruction is equivalent to the desired record inequality or to determination, identify that equivalence. Do not count a restatement as progress.

If the first-break event is compatible with all the constraints examined, state exactly that. Do not infer that an actual collision exists, or that no future dynamical argument can exclude one.

Keep this focused. Analyse the most promising consequence thoroughly rather than opening a catalogue of unrelated invariants.

8. Required outcome and report

Produce a concise paper report, aiming for roughly 2,000–3,000 words excluding exact statements and a compact dependency table.

Include:
- the two notions of first contact;
- the exact local commutation and rotor-discrepancy laws;
- the existence and bounds for τ, or the precise gap if a proposed statement fails;
- the stopped-shadow proof with exact endpoints;
- what the plateau boundary adds;
- any genuinely new actual-history obstruction;
- the first unsupported implication that remains.

For each principal claim identify:
- all hypotheses;
- its status: inherited kernel theorem, earlier paper deduction, or new paper deduction;
- its source dependencies;
- whether it adds information about actual reachability.

Give a calibrated verdict:
A. a new obstruction excludes a clearly specified family of possible collisions;
B. a new conditional constraint or exact normal form is obtained, without excluding an established family;
C. the route adds no useful constraint beyond the reviewed results, with the reason explained.

A narrower verdict is acceptable. Do not force a positive result.

If the stopped-shadow/local-break theorem is sound and useful, finish with the smallest suitable next Lean statement and a dependency outline. Do not implement or compile it.

State plainly that determination on R remains open unless a complete new proof actually closes it. Infinitely many isolated returns already proved does not establish universal isolation.

9. Paper-only execution boundary

No Lean source or proof file may be written or changed.

Do not run:
- Lean, Lake, the repository verifier, an exporter or nanoda;
- #eval, #reduce, compiled probes or stage calculations;
- a simulator, Golly, replay experiment or trajectory enumeration;
- a solver, concrete-assignment search, benchmark or empirical measurement.

Reading existing proofs and evidence is authorised. Symbolic mathematics and generic local arithmetic case analysis are authorised. No new concrete blank stage may be calculated, including in scratch work.

Read-only git inspection, hashing, citation checks, byte-prefix checks and ordinary document preparation are authorised. Do not present citation checking as proof verification.

10. Completion

Verify:
- the old end-strip report is an exact byte prefix;
- all other baseline tracked files and existing archives are unchanged;
- the author’s untracked material is preserved;
- the final report’s claims match the derivations and their stated hypotheses.

Keep provenance concise and accurate. Attribute writing and checking to the parties who actually performed them. Report material failures or refusals without creating additional procedural rules for this milestone.

Make one local commit by explicit paths containing only the authorised append and new documentation/evidence. Do not push, tag, amend or change GitHub settings.

Proceed with routine authorised work without intermediate approval requests. If an action is refused, preserve the prepared work and report the refusal without bypassing it.

Stop after the verified paper milestone and hand-back. No Lean implementation, further stage evaluation, empirical run or Addendum 4.
```
