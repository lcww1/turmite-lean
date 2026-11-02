# Commission — bounded paper-only milestone on whether the residual parity bit is determined by permitted current data (recorded verbatim)

Received 2026-11-02 (the orchestrating session's clock: about 20:03 GMT); recorded 2026-11-02 20:34:53 GMT, before any other work of the milestone, on branch `lean/m6-current-data-determination-2026-11-02` created at 2026-11-02 20:34:40 GMT from commit 9e3156f36b457086bb482bcea7fb3a9e4e360ec3 (confirmed as HEAD on branch `lean/m6-last-contact-parity-2026-11-01` at 2026-11-02 20:34:29 GMT; the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; no `docs/m6_current_data_determination_*` path existed). The commission text below is appended by `cat` from the file supplied by the orchestrating session (127 lines, sha256 115b646785f967f6bc2547f40b56725a01616858dc04110dae49d009a7bf3f9c), not retyped.

---

Continue in /Users/liamwelsh/Claude/turmite-lean from commit
9e3156f36b457086bb482bcea7fb3a9e4e360ec3.

The last-contact Lean proofs are accepted, subject to the report
correction below. Complete a bounded PAPER-ONLY milestone on whether
the residual parity bit is determined by permitted current data.

Confirm HEAD and the unfiltered working tree, create a dedicated
branch, and record this commission verbatim with the actual clock
time before work. Preserve unrelated pre-existing material.

Do not modify Lean sources, theorem statements, verifiers, operational
definitions or any existing evidence archive. Preserve all frozen M6
files. Keep vant-hunts and Turmites read-only.

1. Append the report correction.

Append a labelled correction to m6_last_contact_parity_report.md,
preserving all earlier bytes.

Section 9's “equivalently” is not established. Recovering the last
contact index j and the predicate
  Exchanged (lapIter j σ₀) w ∨ OnGamma (lapIter j σ₀) ⟨w,s⟩
is sufficient to recover contactValue, but is not shown necessary.

The target is the single combined parity bit. Determining that bit
need not require determining either historical ingredient separately.

This is a prose correction; no Lean theorem needs alteration.

2. Specify the current-data question precisely.

Audit the actual reviewed interfaces and state exactly what a proposed
recovery rule may consume:

- the existing stored state and its stored parity information;
- rotor answers only outside Material;
- visitedness answers only outside NDom;
- legitimately generated context, request and path information.

Separate operational inputs from semantic parameters and proof
hypotheses. In particular, check whether the absolute return index i
is actually supplied to the relevant operation. Fixing blank and i
already fixes the history mathematically; that alone is not a
current-data recovery theorem.

Do not allow actual counters, historical states, contact witnesses,
newly supplied parity answers or correctness proofs to become hidden
computational inputs. Audit whether presentations, fuel or packets
chosen from actual history could encode information unavailable from
the permitted data.

Retain the registered class-independent certificate policy. Distinguish
facts used to prove correctness on R from information supplied to an
operation.

3. Distinguish three possible achievements.

State separately:

(a) determination by the entire permitted state and oracle functions;
(b) determination by finitely many lawful observations;
(c) a terminating operational recovery rule with justified access and
    termination requirements.

Do not infer one of the stronger achievements from a weaker one.
Existing footprint determinism concerns executions with their supplied
inputs; it does not itself recover the missing correct parity value.

For any comparison of two admissible situations, specify the return
indices, state equality or correspondence, component identification,
and oracle agreement actually required. Do not silently assume equality
of full oracle functions from equality on one finite transcript.

4. Investigate at most two substantive mathematical routes.

One route should seek the combined bit directly from current geometry,
visitedness and stored information, without requiring recovery of j.

A second route may investigate reconstruction of sufficient historical
information, but must identify its extra information and termination
requirements explicitly.

For each route provide:
- a precise proposed lemma or invariant;
- its exact class and hypotheses;
- the permitted information it uses;
- a proof, or the first genuinely unproved step;
- whether it would establish (a), (b) or (c).

Do mathematical work on these routes, not merely a restatement that
equal accessible data should imply equal labels. Do not force a positive
result. If both routes remain open, identify the smallest substantive
missing lemma and explain why proving it would advance the programme.

5. Keep reachability and necessity separate.

A counterexample in class A, or two arbitrary certified configurations,
does not establish an obstruction on the blank trajectory R. Any
R-specific indistinguishability claim must justify blank reachability
and the relevant request occurrence.

Do not infer request existence, necessity or residual elimination from
the conditional request theorems. Retain the proved persistence horizon:
through T_(i+3), not indefinitely.

6. Deliver a concise mathematical report and recommendation.

Create a new report containing the access contract, the correction,
the two-route analysis and one recommended next theorem with a proposed
Lean statement and dependency outline. Label proved deductions,
conjectures and unproved bridges distinctly.

Stop before implementing that theorem. Do not add wrapper theorems
solely to repackage the historical identity.

Verify document references, the append-only correction and preservation
of all existing sources and archives. The baseline is 4,504 signatures,
8,299 kernel records and 43 evidence archives containing 275 files.
No verifier regeneration is needed for this paper-only milestone.

Commit only the explicitly authorised documentation paths. Do not push
or amend an earlier commit.

No empirical validation, simulation, trajectory replay, witness run,
dump inspection, statistic recomputation, benchmark, trajectory
extension, token creation, executable extraction or Addendum 4.
