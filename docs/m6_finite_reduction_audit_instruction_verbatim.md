# Commission — bounded paper-only milestone auditing whether ambiguity on the blank trajectory reduces to a finite, index-free reachability problem (recorded verbatim)

Received 2026-11-06 (the orchestrating session's clock: about 19:17 GMT); recorded 2026-11-06 19:36:27 GMT, before any other work of the milestone, with branch `lean/m6-finite-reduction-audit-2026-11-06` checked out at commit 84c46a4821b7133ab39b0ee38896891c872678ee. The milestone's agent confirmed that commit as HEAD on branch `lean/m6-reflection-changes-2026-11-05` at 2026-11-06 19:32:44 GMT (the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; neither `docs/m6_finite_reduction_audit_instruction_verbatim.md` nor `docs/m6_finite_reduction_audit_report.md` existed). The agent's own branch-creation command, `git switch -c lean/m6-finite-reduction-audit-2026-11-06`, was refused by its permission classifier at about 19:33 GMT and was not retried; the orchestrating session, not the milestone's agent, re-ran the preflight and created the branch from the same commit at 2026-11-06 19:34:33 GMT (HEAD unchanged, 17 porcelain lines, all `??`, both authorised files absent); the agent re-confirmed branch, HEAD and the 17 untracked entries at 19:35:40 GMT. The record was written in the milestone's scratch directory at 19:36:27 GMT, because the first placement command (a compound command chaining the `cp` with read-only checks) was refused by the agent's permission classifier at about 19:36 GMT; on the orchestrating session's instruction it was resubmitted as a single-purpose `cp`, which the milestone's agent submitted immediately after the clock read 2026-11-06 19:39:10 GMT, with this paragraph amended to state these facts and the commission text unchanged. The commission text below is appended by `cat` from the file supplied by the orchestrating session (80 lines, sha256 51d0421055845882a9720b4245db28ec38a51020fcf037c7699d3563770f2c24), not retyped.

---

Begin a bounded, paper-only milestone: audit whether ambiguity on the blank trajectory reduces to a finite, index-free reachability problem.
Work in `/Users/liamwelsh/Claude/turmite-lean` from reviewed baseline `84c46a4821b7133ab39b0ee38896891c872678ee`. Confirm HEAD and the unfiltered tree, preserve the author’s untracked material, create a dedicated paper branch, and record this commission verbatim with the clock time before substantive work.
Preserve all Lean sources, scripts, generated statements, evidence archives and frozen M6 files. Keep `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` read-only.
This is mathematical analysis only. Do not implement or execute a search, evaluate a trajectory, inspect empirical witnesses, rerun validation, build a new validator or begin Addendum 4. Do not run the verification pipelines, since no proof source is changing.
The candidate route below is a proposal to prove or reject, not an authorised conclusion.

1. Fix the target and access contract.

The input is an authentic odd-return situation on R: its stored record, the existing restricted rotor and visitedness oracles, and a representative half-edge e. The return index and current full symbol field are not operational inputs.
Define the semantic target as the set of crossing-parity labels at e over ALL odd blank returns having the same complete permitted data. The indices may differ. Treat equality of restricted oracle functions with their dependent domains explicitly.
The desired output of the proposed procedure is an exact nonempty subset of `{0,1}`:

* a singleton certifies determination at this input;
* both values certify ambiguity, with actual blank-return witnesses.

Do not assume either outcome occurs universally. Do not substitute the set of certified alternatives for the set of blank-reachable alternatives.

2. Audit lawful recovery of the complete visited set.

Investigate whether a finite exploration from the origin can enumerate the current visited set using stored N on its domain and the visitedness oracle only outside that domain.
Derive from `Walker.step`:

* finiteness at every finite time;
* connectivity and origin membership at the relevant returns;
* the exact convention that a cell becomes visited when a step is taken there.

Specify the exploration and its finite frontier of negative answers. Prove that, among authentic blank-return situations agreeing on the record and those answers, this frontier excludes additional visited cells outside the enumerated set.
A finite sample of negative answers alone is insufficient: connectivity must justify its completeness. No externally supplied bounding box, exhaustive visited-set list or history-dependent fuel may be assumed.
Separate mathematical finiteness from an effective enumeration under the existing access model. Identify any missing representation or domain-decision lemma.

3. Audit a finite projection of the blank walk.

Given the recovered finite set D, construct on paper a finite state space sufficient to represent the blank walk while it remains relevant to situations whose visited set is D.
Account explicitly for:

* symbols on D and their known values outside D;
* head position and heading;
* visitedness within D;
* the counter information needed for crossing parity;
* the information needed to recognise odd returns.

Do not claim the existing `WalkerState` is finite: its counters are unbounded. If counters are reduced modulo 2, prove that the projection commutes with the genuine step and preserves every quantity used by the proposed comparison. Justify a finite set of physical edges, including boundary crossings and their two half-edge representatives.
Handle departure from D using the exact visitedness convention and monotonicity. Explain why it permits stopping without losing a later matching return.
Derive a conservative state-count bound from D. Distinguish a bounded representative of an observable state from a bound on the unknown actual time or return index. Repetition must preserve all relevant state, label and return-parity information; repetition of rotors alone is insufficient.
Use the reviewed first-return results to justify the correspondence between origin encounters and lap indices. Do not supply the actual index to the procedure.

4. Audit finite comparison with the input data.

Show how to compare a generated candidate return with the complete permitted data using finitely many lawful observations and stored-field reads.
For the rotor field, use the existing recovery inside the material and the restricted oracle outside it. Justify all values inferred from blankness outside the visited set.
For the complete stored record, do not assume decidability of arbitrary function equality or silently assume an exhaustive arc presentation. Investigate whether a finite carrier or spatial bound can be derived from D and the reviewed all-left geometry and finite-support results.
Account for all ten record fields, both timestamps, companion arcs, and the dependent N and π domains. Give an explicit finite comparison criterion and prove its equivalence to full equality on authentic candidates, or identify the precise missing lemma.
Respect the original restrictions on using presentation order and supplied fuel. Neither may encode history.

5. Establish the exact consequence—or the obstruction.

If the preceding steps close, give paper proofs of:

* termination on every authentic odd-return input on R;
* soundness: every reported label has a compatible actual blank-return witness;
* completeness: every compatible odd blank return contributes its label, even if its index is beyond the finite search prefix;
* nonemptiness from authenticity;
* dependence on finitely many lawful observations, with an explicit account of those observations.

Assess whether this proves, specifically on R, that determination by the entire permitted data implies a terminating recovery procedure through singleton output. Do not claim a converse between the previously defined achievements without proving every additional hypothesis needed here.
Explain how a two-label result would yield genuine R-specific non-determination, while a singleton result at one input would not prove universal determination.
If the route fails, identify the first unsupported implication and state the smallest missing theorem or counterexample. Do not hide an exhaustive presentation, adequate budget, equality test or reachability assumption in the procedure’s inputs.

6. Report and stop before implementation.

Produce a concise report distinguishing:

* existing kernel-checked results, with verified repository citations;
* new paper deductions, with complete arguments;
* unproved bridges;
* proposed Lean statements for the next bounded milestone.

Include an adversarial check covering disconnected or incompletely explored visited sets, the pending arrival at an unvisited cell, unbounded counters, repeated projected states, odd-return recognition, dependent oracle domains and full-record equality.
Keep the main argument concise; place supporting definitions or dependency tables in an appendix. State explicitly that no search or trajectory was executed and make no practical-performance claim.
The baseline is 4,727 signatures, 8,549 kernel records and 46 evidence archives containing 307 tracked files. Verify preservation by read-only comparisons. Commit only the verbatim commission and the new report, without pushing or amending earlier commits. Report the commit, conclusions, unresolved obligations and accurate attribution.
