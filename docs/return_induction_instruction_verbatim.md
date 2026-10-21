# Lean return-induction milestone — the author's instruction (verbatim)

Received 2026-10-21, before 11:56 BST (the clock at the first command of the assignment); recorded inside turmite-lean, the vant-hunts living record being read-only under this assignment.

---

Advance the Lean dynamical programme from finite-support closure to actual return induction and crossing-parity certificates. First complete the verification-path correction identified in review.
Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is `d0d0913`. Preserve intervening work and pre-existing changes. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including their Git metadata.
Preserve all frozen M6 files, M7 manuscripts and research records. Use THEOREM.md’s conventions, Steps 1–2 and 6, the existing Parity modules, and their correspondence reports as references.

1. Complete the verification-path correction before new mathematics.

Review found that `scripts/verify_parity.sh` checks only literal spellings of two historical directories. Dot-path, absolute-path and symlink aliases bypass it, as do descendants of historical archives. Existing destinations are also accepted despite the script’s “must be new” requirement.
Fix this narrowly:

* Require explicit EVIDENCE, failing before any write when it is missing or empty.
* Resolve destinations against the actual repository root, accounting for dot segments, existing parent symlinks and absolute paths.
* Refuse historical evidence directories and paths beneath them, including the parity-certificate, one-lap-realisation and finite-rotor-support archives.
* Require a genuinely new destination; reject existing files, directories and symlink destinations.
* Confine output to authorised locations.
* Complete these checks before creating directories, building, regenerating signatures or writing evidence.

Rehearse refusals on scratch copies only. Cover missing input, historical names with trailing slashes, dot-path aliases, absolute aliases, symlink aliases, archive descendants and existing destinations. Prove that refused cases invoke no build and change no files. Verify that an explicit fresh destination succeeds.
Preserve all historical evidence byte-for-byte. Document the corrected usage without rewriting historical reports. Keep this correction separately reviewable.
Do not begin the new mathematical work until these checks pass. If they fail, report the failure and stop.

2. Define the starting class and actual execution.

Define block-aligned starts faithfully: symbols are 0 or 2 everywhere, with finitely many nonzero cells. Prove that this gives:

* Even initial symbols.
* Finite rotor support.

Start the actual walker at `(0, N)` with empty visited set and zero crossing counters. Reuse the existing microscopic `step`, `run`, `initial` and head conventions unchanged.
Let W(n) denote this actual execution. Its counters must be the counters updated by actual moves, not a separately postulated lap recurrence.
Construct the initial zero-label certificate using `evenZeroCertificate`, with origin label 0. Certificate existence at later returns must be derived, not assumed.

3. Construct and identify all successive returns.

Using the existing results:

* `finiteOrigin_of_finiteRotorSupport`
* `finiteRotorSupport_lap` and its iteration
* `Certificate.propagate`
* `Certificate.h1`
* `one_lap_realisation`

construct return times T_i and prove:

* T_0 = 0.
* T_{i+1} > T_i.
* W(T_i) has head `(0, N)`.
* There is no head return strictly between T_i and T_{i+1}.
* Every actual head return is one of the T_i.

The last point must establish that this is the complete return sequence, rather than merely an infinite subsequence. Derive unboundedness from positive lap lengths as needed.
You may use minimal frozen periods or the proved one-lap existence theorem to define the lengths. Prove any uniqueness needed to reconcile choices. Do not define a return structure whose fields assume recurrence or the desired execution identities.
Establish execution composition and state-restart lemmas as necessary. Restarting at T_i must preserve the complete updated state, including visitedness and counters.

4. Prove the exact return-state identities.

For every i, prove that the actual state at T_i agrees with:

* `lapIter i σ₀` for symbols.
* The corresponding `visitedIter` for visitedness.
* The corresponding `countersIter` from zero for crossing counts.

Prove that finite rotor support persists and that the propagated certificate supplies H1 at every return. No finiteness or H1 hypothesis may remain separately assumed at each return.
Retain exact symbols modulo 4 and natural-number counters, not merely their parities.

5. Identify the certificate with actual crossing history.

Prove, for every return and half-edge p:

```
propagated_certificate_i.τ p
  = actual_crossing_count_at_T_i(p) mod 2.
```

Use the zero initial labels and counters, exact one-lap realisation, and `lapLabels_eq_counters_mod`. This equality is a conclusion, not a certificate field or input assumption.
Connect the actual counters to the number of moves crossing the physical edge. Preserve the convention that time zero adds no axis crossing and each completed lap contributes its final axis crossing once. Establish the visited-set interpretation as well.
Consequently prove at every return:

* Actual crossing parity is constant along each frozen curve.
* The cell parity identity (PI) holds.
* The origin-curve label is i mod 2.
* Labels vanish through unvisited cells.
* Doubly passed origin-curve cells have even symbols.

Include the blank-start corollary. Do not import reflection symmetry: the target covers all block-aligned L²R² starts.

6. Verification, scope and reporting.

Add new modules and minimal build integration. Preserve existing definitions and theorem meanings. Use the current toolchain and standard library.
All completed theorem files must compile. Follow AGENTS.md’s build requirements, run the relevant preservation checks, and produce a dedicated kernel dependency audit in a fresh evidence directory.
No sorry, admit, project-specific unproved axioms, native_decide or equivalent proof bypasses.
Deliver exact theorem statements, assumptions, manuscript correspondence, verification evidence and a clear account of what is now connected to actual dynamics. If a proof obstruction remains, report it precisely and preserve compiling partial results without weakening definitions silently.
Keep this milestone bounded. Do not begin M6 decision-domain extraction, the twin theorem, the anchor algorithm, residual elimination on R, trajectory dilation or Addendum 4. The new recurrence result must not be presented as resolving M7’s residual.
No empirical execution is authorised: no sample trajectory evaluation, simulation, validator, preflight, replay, witness generation, benchmark, binary dump read, witness-statistic recomputation or token use. Generic Lean proofs, compilation and scratch verification-path checks are authorised.
Do not append to the protected research living record. Commit only explicit authorised Lean paths, without amending or pushing. Finish with the commit hash, path-check results, proved dynamical statements, kernel verification and remaining bridge to the M6 interfaces. Stop there.
