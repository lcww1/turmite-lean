# Commission — bounded milestone on last-contact certificates for the actual crossing parity of emitted-request components (recorded verbatim)

Received and recorded 2026-11-01 23:03 GMT, before implementation, on branch `lean/m6-last-contact-parity-2026-11-01` created from commit b0d60c30e1be48586bd8a1c2f36dd2e566042554 (confirmed as HEAD on branch `lean/m6-request-localisation-2026-11-01` at 2026-11-01 23:02:34 GMT; the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; `docs/m6_last_contact_parity_evidence` did not exist). The commission text below is appended by `cat` from the file supplied by the orchestrating session (185 lines, sha256 45b8ed3c8e4d689070d632c5c2b87cb047d2ca076770b0fcd15f19b7acd87582), not retyped.

---

Continue in /Users/liamwelsh/Claude/turmite-lean from commit
b0d60c30e1be48586bd8a1c2f36dd2e566042554.

The request-localisation proofs are accepted. Complete a bounded Lean
milestone on last-contact certificates for the actual crossing parity
of emitted-request components.

Confirm HEAD and the unfiltered working tree, create a dedicated branch,
and record this commission verbatim with the clock time before
implementation. Preserve unrelated pre-existing material.

Preserve all existing definitions and theorem statements. Do not change
tracers, caches, schedules, compression, packets or captured execution.

0. Apply the review’s prose corrections.

Correct the prose around compressed_input_certificate, including its
module summary: v is the supplied value w (coord sched a), not the
coordinate itself.

Append a labelled correction to the request-localisation report:
the component is untouched during laps i, i+1 and i+2, and persists to
T_(i+3); no theorem classifies every later contact as a decision-cell
contact.

Record that the reported Turmites .git/objects timestamp change has an
unconfirmed cause. A directory mtime alone does not establish a
temporary-object write/unlink or identify the responsible process.
Do not modify either protected reference tree.

1. Define contact with the fixed current component.

Fix the T_i component K through a half-edge p.

For j < i, define contact to mean that some cell of this fixed K lies
on Gamma_j. Use the current component’s cell set throughout.

Do not silently replace it with the component through p in T_j:
before a persistence theorem is proved, those components may differ.

Derive from the reviewed visited-set recurrence that a cell visited at
T_i was on Gamma_j for some j < i. Handle i = 0 explicitly.

If some cell of K is visited at T_i, prove existence and uniqueness of
the greatest contact index j < i, with a contact witness and absence
of every later contact before i.

The bounded index range supplies the maximum. Do not assume a
last-contact index exists, and do not call it the component’s birth
time.

2. Prove persistence after that contact.

For j the greatest contact index, derive that every cell of the fixed
current component is untouched during laps j+1 through i-1.

Prove that its component at every return from j+1 through i is the same
set of half-edges as at T_i. Establish a two-way connectivity
equivalence, not merely survival of a path.

A general lemma transferring a component between tilings that agree
on all its cells may be useful. Prove it in both directions; do not
assume the earlier component is already the current one.

Derive preservation of actual crossing counters and parity throughout
this interval, retaining the original start and absolute return times.

For a component with the reviewed ComponentCertificate at i, extend
these conclusions through T_(i+3), using its existing untouchedness
during laps i, i+1 and i+2.

3. Prove a local parity formula at a contact.

First work with a general Certificate σ V o, without fixing o to 1.

For a cell w on Gamma(σ) and any side s, prove the following formula
for the updated label:

  lapLabels σ C.τ ⟨w,s⟩ =
    if Exchanged σ w ∨ OnGamma σ ⟨w,s⟩
    then o + 1
    else o.

Derive the cases from the reviewed gamma-label, exchanged-uniform,
cell-parity and flip-law results. Include doubly passed cells and
both entry and exit sides.

Then instantiate it at the actual return j, obtaining

  historyParity σ₀ hb (j+1) ⟨w,s⟩ =
    if Exchanged (lapIter j σ₀) w
       ∨ OnGamma (lapIter j σ₀) ⟨w,s⟩
    then natParity (j+1)
    else natParity j.

The last-contact index may be even. Do not apply an odd-return-only
anchor theorem there without deriving the required generalisation.

4. Identify the current component’s raw label.

For a last-contact witness ⟨w,s⟩ belonging to the current component
and with w on Gamma_j, combine:
- the local formula at j+1;
- component identity from j+1 to i;
- constancy of actual crossing parity on a component;
- preservation after the last contact.

Conclude that historyParity σ₀ hb i p equals the historical expression
above. Prove independence from the chosen contact cell and side at
that greatest index.

For a ComponentCertificate at i, include the extension through
T_(i+3).

This is a historical certificate. Its index and predicates concern
earlier actual states. Do not claim they are recoverable from S_i,
the present rotor oracle or the present visitedness oracle.

5. Connect it to emitted requests.

For an actually emitted traceDX request, derive the needed geometric
certificate and visitedness from the reviewed localisation theorems.
Do not assume them alongside the request.

Give concise schedule and compressed-representative corollaries using
the existing provenance and membership results. Add a blank-start
specialisation with semantic record and correct actual oracles.

Keep these distinctions explicit:
- the formula identifies the actual raw curve label;
- an arbitrary supplied answer v need not equal that label;
- equating v or a vector entry with the certificate requires the
  existing answer-correctness or schedule-scoped CompCorrect premise;
- any decision-parity corollary applies ctx.kind.bitOf exactly once.

An already emitted request needs no new adequate-budget hypothesis.
Use the weakest justified assumptions, and keep visitedness
correctness wherever it is needed to obtain a prior contact.

6. Scope and verification.

Add no oracle questions, transcript, cache operation, packet field or
operational evaluator. The unchanged execution’s footprint and
determinism results remain applicable.

Explain exactly what is proved and what remains open: the result
identifies a historical source of the label; it does not determine
that label from current accessible data, prove requests exist on R,
establish necessity, or eliminate the residual.

Before any verification write, protect
docs/m6_request_localisation_evidence alongside all previous archives:
42 archives containing 265 tracked files, preserved byte-for-byte.

Preserve all 4,444 existing named signatures and all 8,225 existing
kernel dependency records exactly. Use a genuinely new evidence
destination.

Run required builds, statement probes, kernel audits and inclusion
checks. Attribute every added declaration and auxiliary record.
Rehearse destination refusals only in scratch, retaining the dangling
symlink case; expect 55 checks including the control. Run the root
verifier in scratch and compare regenerated outputs byte-for-byte.
Report failures, fixes and reruns honestly.

No sorry, admit, new axioms, native_decide or equivalent shortcuts,
including in scratch probes.

Treat /Users/liamwelsh/Claude/vant-hunts and
/Users/liamwelsh/Claude/Turmites as strictly read-only, including Git
metadata, caches and generated files. Run commands from turmite-lean
or an authorised scratch directory.

Preserve every frozen M6 document, plan, tool, run output, transcript
and hash list. No empirical validation, simulation, trajectory replay,
witness runs, dump inspection, statistic recomputation, benchmarks,
trajectory extension or token creation.

Stop after the last-contact parity certificate and its request
corollaries. Do not begin residual elimination, automatic budgets,
infinite iteration, cross-stage caching, executable extraction or
Addendum 4.

Commit only explicit authorised paths. Do not amend earlier commits
or push. Attribute contributors accurately.
