# Commission — bounded paper-only investigation of the planar-enclosure idea (recorded verbatim)

Received 2026-11-13 18:02:49 GMT (the session transcript's stamp on the author's pasted message: 18:02:49.249Z). Recorded 2026-11-13 18:09:31 GMT by the orchestrating session (Claude Fable 5.2), before any source was read and before any document of the milestone was written. Its clock (`date -u`): at 18:07:57 its first reading and preflight read HEAD `33418964ea0b6e663141fc5cd9fde2122cbf538d` on `lean/m6-frontier-history-2026-11-13`, repository root `/Users/liamwelsh/Claude/turmite-lean`, unfiltered working tree 17 untracked entries (the author's; 1,514 files with `-uall`) and no tracked change, 69 local branches, 4 tags, 4,835 tracked files; at 18:08:55 the commission was saved byte for byte from the session transcript's record of the paste (151 lines, 9,203 bytes, sha256 `06c432afbadb46857703b9a1dd9e0a6f837ac418525d00a78902ac192475f0f6`) and read back against the paste; at 18:09:07 the branch `lean/m6-planar-enclosure-2026-11-13` was created from that baseline, alone in its command. Everything below the rule is the commission exactly as pasted.

---

Begin a bounded paper-only investigation of the planar-enclosure idea: determine whether it supplies a constraint on actual blank-history collisions beyond the existing certificate equations.

Work in /Users/liamwelsh/Claude/turmite-lean from reviewed baseline:
33418964ea0b6e663141fc5cd9fde2122cbf538d

Confirm HEAD, repository root and the unfiltered working tree. Preserve the author’s untracked material. Create a dedicated branch and record this commission verbatim with the clock before substantive work. Target Git operations explicitly at the repository.

Preserve every existing Lean source, definition, theorem statement, script, report and evidence archive, including frozen M6 files. Keep /Users/liamwelsh/Claude/vant-hunts and /Users/liamwelsh/Claude/Turmites untouched.

This is a mathematical investigation, not a formalisation or execution milestone. Read-only inspection and routine document/Git operations are authorised. No trajectory or candidate evaluation, empirical run, Golly run, synthetic trajectory, executable implementation, Lean compilation, build, verifier, extraction, push, tag, amendment or Addendum 4 work is authorised.

Respect tool refusals. Do not resubmit refused content under another filename or through another tool. Return the affected material and the refusal to the orchestrating session.

1. Establish the reviewed starting point.

Read:
- docs/m6_frontier_history_report.md;
- the appended corrections to docs/m6_collision_paper_report.md;
- the relevant certificate, admissible-change, reflection, return-data and last-contact definitions;
- the planar-enclosure suggestion in the preceding milestone’s sealed sketch, available in the durable scratch archive:
  /Users/liamwelsh/.claude/projects/-Users-liamwelsh-Claude-Turmites/scratch-archive/m6-frontier-history-2026-11-13/orchestrator/sketch_frontier.md

Treat the sketch as an unproved proposal.

The previous milestone’s verdict C stands: its last-contact comparison does not exclude collisions. F15 is an equivalence with the open injectivity statement, not an impossibility theorem for other approaches.

Use the existing definitions of BlankReturnDataEq and OddBlankReturnDataInjective without weakening them. Keep semantic decision domains separate from emitted requests.

2. Define the planar objects precisely.

Start with the proposed interpretation:

N_k(v) = the number of laps before k whose bounded interior contains v,
possibly reduced modulo 2.

Determine the correct domain of v and the correct incidence relation to the repository’s cells, physical edges and half-edges. Specify coordinates or an explicit identification. Do not alternate between cell centres, cell corners and complementary regions without a proved translation.

Establish whether the relevant finite Truchet origin curves admit the required enclosure notion. Handle:
- cells traversed through both arcs;
- entry and exit orientation;
- the closing edge and origin convention;
- boundary points;
- nested curves;
- the exterior normalisation.

Do not assume a simple polygon, an orientation convention or a Jordan-curve property without supplying the argument needed for this model. A standard planar theorem may be used if its hypotheses are checked explicitly.

Separate unsigned enclosure counts, signed winding numbers and their reductions modulo 2. They are not interchangeable definitions.

3. Test the proposed identities.

Investigate, rather than assume, the following claims:

(a) The actual crossing-parity field λ_k is a discrete boundary or gradient of the enclosure-parity field.

(b) For two returns r < s, the difference
    δ = λ_r + λ_s
    is the corresponding boundary of the interval enclosure-parity field.

(c) The mask M = changeMask δ is recovered by a local rule involving the four corner values of a cell.

State the exact formulas and prove them on paper from the existing definitions. Account explicitly for the blank initial condition, axis edge, reflection and any additive normalisation.

If a proposed identity is false or needs an additional term, correct it visibly. Do not fit conventions to obtain the desired formula.

4. Perform the novelty test before proposing an obstruction.

Ask which conclusions already follow for an arbitrary admissible change in the certified class, without any actual blank-history witness.

In particular, investigate whether:
- cross-consistency and arc constancy already imply the relevant planar integrability;
- finite support and exterior normalisation already supply a potential;
- the mask identity merely restates the certificate’s cell equation;
- reflection and axis restrictions merely reproduce the reviewed reflection results.

If every admissible change already has the proposed parity potential, establish that general fact and identify precisely what the planar reformulation adds, if anything. A useful visual interpretation is not automatically a new dynamical restriction.

Do not infer reachability from the existence of a potential, certificate or reflection-invariant alternative.

5. Investigate the information discarded by reduction modulo 2.

If the parity formulation adds no constraint, examine the integer-valued enclosure count before abandoning the route.

Identify the exact properties supplied by actual history, potentially including:
- its blank initial value;
- its one-lap update;
- nonnegativity or monotonicity, where valid for the chosen definition;
- finite support at each finite return;
- restrictions imposed by every contributing curve being an actual origin curve;
- compatibility with the symbol updates, visited set, orientation and reflection.

For each proposed property, distinguish:
A. a consequence of the certificate equations;
B. a property of an arbitrary nonnegative integer lift;
C. a restriction requiring the actual ordered blank history.

Do not claim that positivity alone is restrictive without checking whether any parity potential admits such a lift. Do not assume that the contributing curves are nested or have a common orientation.

Seek one explicit candidate invariant or incompatibility. Its proof must use information not already encoded in the endpoint certificate equations. Where appropriate, establish its blank base case and preservation under an actual step or lap.

6. Apply the result to the collision problem.

Assume odd r < s with BlankReturnDataEq r s. You may pass to the reviewed frontier witness, retaining the node-(7)/node-(11) distinction and the latter’s frontier condition (H1).

Distinguish that frontier condition from Lean’s H1 hypothesis about doubly passed cells.

Test whether the planar result:
- contradicts every such collision;
- gives a genuinely additional necessary condition;
- excludes only some certified alternatives;
- or simply reproduces the existing ambiguity.

An earlier decision cell is not an earlier collision pair. Do not infer descent without equal permitted data at the earlier pair.

Do not assume equal residual labels, unrestricted sliding, persistence of a component through intervening contacts, reachability of a twin, iterated corner deletion or a global finite cutoff.

If the proposed obstruction is equivalent to injectivity, identify the independent argument needed to establish it. An equivalence alone does not complete that argument.

Deliver one of these verdicts:

A. A complete paper argument excluding actual odd blank-return collisions.

B. A substantive additional constraint on actual history, with its proof and precise remaining gap. Explain why it is not already a certificate consequence. Excluding some certified alternatives alone must be labelled accordingly.

C. The planar formulation adds no established obstruction, or the first unsupported implication remains. Identify the exact point where new dynamical information is needed.

Do not force verdict B. Stop if the route only changes the representation of the known ambiguity.

7. Report and stop.

Authorised repository additions only:
- docs/m6_planar_enclosure_instruction_verbatim.md
- docs/m6_planar_enclosure_report.md

Keep the main mathematical report focused, approximately 2,000 words, with an appendix only where a complete derivation requires it. Use exact source citations for load-bearing facts.

Distinguish repository theorems, previously scratch-checked results, new paper deductions, conditional statements and open claims. Any suggested Lean statement remains uncompiled and must be labelled as such.

Include:
- the precise planar definitions;
- the proved identities and their assumptions;
- the certificate-level novelty test;
- any additional integer-history constraint;
- the collision consequence or first unsupported implication;
- the verdict and one justified recommendation.

Record any correction to an earlier report in this new report; do not alter existing reports or archives.

Verify that all previously tracked files remain byte-identical and that only the two authorised additions are staged. Commit those paths locally without pushing or amending.

Stop after the paper verdict. Do not begin another milestone, a run, operational integration, residual-elimination claims or Addendum 4.
