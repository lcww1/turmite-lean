# Lean finite-rotor-support milestone — the author's instruction (verbatim)

Received 2026-10-21 at 11:29 BST by the clock (recorded inside turmite-lean; the vant-hunts living record is read-only under this assignment). The author's preceding "push it" was interrupted by the author before any push and was not executed; nothing was pushed.

---

Prove in Lean that finite rotor support gives finite origin curves and is preserved by the existing lap operation. Also fix the verification output-path issue identified in review.
Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is commit `81a023c`. Preserve intervening work and pre-existing changes. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including their Git metadata.
Read THEOREM.md Step 2’s finiteness argument, the existing Parity modules, and the parity-certificate and one-lap correspondence reports. Reuse the established Truchet geometry and finite-component machinery.

1. Define finite rotor support precisely.

Introduce a predicate expressing finiteness of

```
{x : Cell | rotorOf (σ x) = right}.
```

Use the existing finite-carrier conventions or prove their equivalence to your chosen representation.
This is finiteness of the R-rotor cells, not finiteness of the nonzero symbols. Symbols equal to 1 have rotor L; do not silently strengthen the hypothesis to finite symbol support.
The principal results must apply to arbitrary symbol fields satisfying finite rotor support. They must not assume H1, a certificate, block alignment, reachability, reflection symmetry or prior termination.

2. Prove finite origin components.

Prove the manuscript-facing result:

```
finite rotor support of σ → FiniteOrigin σ.
```

A suitable route is:

* Define the all-L rotor configuration using the existing checkerboard-twisted tile table. It is not a spatially constant tile.
* Prove its components finite, for example through the four-arc loops or an equivalent explicit period argument.
* Represent the finitely many R-rotor cells as an existing `ExchangedCells` value, with the required enumeration and membership proofs.
* Prove that switching those cells in the all-L tiling gives `tiling σ`.
* Derive any termination hypothesis needed by the reconstruction machinery from the proved finiteness of the all-L components.
* Use the existing finite affected-component results for components meeting the switched cells, and the unaffected-component results for those avoiding them.

Inspect `TruchetOrientation.component_finite`, `finite_affected_implies_termination`, and `UnaffectedComponents` before introducing parallel machinery.
Do not assume termination or finiteness of the resulting configuration to prove the target. Distinguish affected and unaffected components explicitly.
Proving every component finite is appropriate if it follows naturally from this argument; include the origin-component corollary needed by `one_lap_realisation`.

3. Prove preservation by laps.

Prove:

```
finite rotor support of σ →
finite rotor support of lapSymbols σ.
```

First establish that the cells of the origin curve form a finite set under `FiniteOrigin σ`. Connect this set precisely to `visitCount σ x > 0`.
Prove the support containment:

```
R-rotor cells after the lap
  ⊆ initial R-rotor cells ∪ cells of the initial origin curve.
```

Use the existing untouched-cell and local-update results: a cell outside the origin curve has visit multiplicity zero and keeps its symbol and rotor.
Combine this containment with the preceding finiteness theorem. H1 and certificate existence are unnecessary for this preservation result; do not introduce them.
Also establish the finite changed-cell set where useful for correspondence with `ExchangedCells`. State whether each constructed finite set is exact or merely a covering set.
Keep the existing definitions of `lapSymbols`, `OnGamma`, `visitCount`, `Exchanged` and `FiniteOrigin` unchanged.

4. Fix verification output handling.

`scripts/verify_parity.sh` currently defaults to the historical `docs/parity_certificate_evidence` directory while auditing the expanded module set. Remove that silent default.
Require an explicit `EVIDENCE` destination. When it is missing, stop with a clear message before creating directories, building, regenerating files or writing evidence.
Use a new destination for this milestone. Preserve the earlier parity-certificate and one-lap evidence directories byte-for-byte; do not refresh their signatures, audits, logs or reports. Refuse destinations that would overwrite those historical evidence directories.
Update current verification instructions to show the explicit destination. Preserve historical instructions and reports as historical text.
Verify both behaviours:

* Missing `EVIDENCE` fails before any write.
* An explicit new destination produces the expected successful verification evidence.

Keep this correction narrow; do not redesign unrelated verification infrastructure.

5. Verification and deliverables.

Use the existing toolchain and standard library. Add new modules with minimal build integration, and extend the dedicated verification entry point and kernel audit to cover them.
All completed theorem files must compile. Follow AGENTS.md’s build requirements and run the relevant preservation checks.
No sorry, admit, project-specific unproved axioms, native_decide or equivalent proof bypasses in final deliverables.
Deliver:

* The finite-support definitions and proved theorem statements.
* The proof connecting finite rotor support to `FiniteOrigin`.
* Lap preservation and its support-containment lemmas.
* The verification-path correction.
* A correspondence report, build evidence and kernel dependency audit.
* Confirmation that prior proof meanings and historical evidence remain unchanged.

Do not begin the induction over all actual returns, the certificate/history identification at every return, M6 decision-domain extraction, the twin theorem, the anchor algorithm or residual elimination on R. Explain how the new results enable the later return-induction milestone without claiming it completed.
Preserve all frozen M6 files and all M7 manuscripts, records and archives. Do not append to the protected research living record.
No empirical work is authorised: no simulation, sample trajectory evaluation, validator, preflight, replay, witness generation, benchmark, binary dump read, witness-statistic recomputation or token use. Lean compilation, proof checking and verification-path checks are authorised. Do not begin Addendum 4.
Commit only explicit authorised Lean paths on the dedicated branch; do not push. Finish with the commit hash, exact theorem statements and assumptions, verification results and remaining bridge to recurrence. If a proof obstruction remains, report it precisely and retain compiling partial results without weakening definitions silently. Stop there.
