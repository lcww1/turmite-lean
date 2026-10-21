# Return-induction milestone — correspondence report

Status: **COMPLETE within its bounded scope.** For every block-aligned L²R² start the actual walker's complete return sequence is constructed and identified with the abstract lap iteration — exact symbols modulo 4, the visited set and natural-number crossing counters — and the propagated certificate is proved equal to the actual crossing history modulo 2 at every return. The verification-path correction identified in review was completed first, separately committed as `21cd345`, and passed its rehearsal before any new mathematics was written. No empirical execution occurred.

Branch `lean/return-induction-2026-10-21` from the reviewed baseline `d0d0913`. The instruction is recorded verbatim in [return_induction_instruction_verbatim.md](return_induction_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched.

## 1. The verification-path correction (commit `21cd345`)

`scripts/verify_parity.sh` now requires a non-empty `EVIDENCE`, resolves it with `realpath` against the real repository root (dot segments, absolute paths, symlinks in existing parents), requires it to lie strictly under `docs/`, refuses the historical archives `docs/parity_certificate_evidence`, `docs/one_lap_realisation_evidence`, `docs/finite_rotor_support_evidence` and every path beneath them, and refuses any destination that already exists as a file, directory or symlink. All checks precede `mkdir`, building, regeneration and writing; a refusal exits 2. Usage: `EVIDENCE=docs/<milestone>_evidence sh scripts/verify_parity.sh`.

Rehearsal ([refusal_rehearsal_log.txt](verification_path_check_evidence/refusal_rehearsal_log.txt), [refusal_rehearsal_layout.txt](verification_path_check_evidence/refusal_rehearsal_layout.txt)): on a scratch replica under the ignored `.lake/` tree holding copies of the three archives, symlink aliases (`alias_link`, a parent symlink, a link to `/tmp`, a dangling link), an existing directory and file, and a `lake`/`lean` shim that records any invocation, twenty cases were refused with status 2 — missing and empty input, historical names with and without trailing slashes, a dot-path alias, an absolute alias, symlink aliases, a descendant through a parent symlink, archive descendants, existing directory/file/symlink destinations, destinations outside `docs/` and outside the repository, and `docs` itself — with no build invoked and the replica's tree checksum unchanged. The fresh destination `docs/verification_path_check_evidence` then succeeded on the `d0d0913` module set ([verify_parity_output.txt](verification_path_check_evidence/verify_parity_output.txt)). The historical archives are byte-identical to the baseline; historical reports are untouched.

## 2. Definitions (`TurmiteLean/Parity/Returns.lean`)

* `BlockAligned σ := (∀ x, σ x = 0 ∨ σ x = 2) ∧ FinitePorts {x // σ x ≠ 0}` — THEOREM.md's block-aligned starts; `BlockAligned.even` (every symbol parity 0) and `BlockAligned.finiteRotorSupport` are proved; `blank` is σ ≡ 0 with `blank_blockAligned`.
* `W σ₀ n := run n (initial σ₀ emptyVisited zeroCounters)` — the actual execution: the existing genuine `step`/`run`/`initial` from the head (0, N), empty visited set, zero counters. Its counters are updated only by actual moves (`counters_eq_moves`, `W_counters_eq_moves`: the count of the moves whose crossed physical edge is `p`'s, from zero at time 0).
* `stageLap σ₀ hs i : Lap (lapIter i σ₀)` — the minimal frozen period of the i-th stage field, chosen from its proved existence (`exists_lap (finiteOrigin_iter i σ₀ hs)`); `Lap.length_unique` proves any two laps of a field have equal lengths, so the choice is immaterial (`stageLap_length_eq`).
* `returnTime σ₀ hs : Nat → Nat` with `returnTime 0 = 0` and `returnTime (i+1) = returnTime i + (stageLap i).length` — defined from the frozen periods only; no field assumes recurrence or any execution identity.
* `stageCertificate σ₀ hb i := (evenZeroCertificate σ₀ hb.even emptyVisited).propagateIter i : Certificate (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) (originIter i 0)` — the initial zero-label certificate of origin label 0, propagated; `stageH1` derives H1 at every stage from it.

## 3. The complete return sequence (proved)

Execution composition `run_add : run (n + m) w = run m (run n w)` and the exact one-lap state identity `lap_final_state : run lap.length (initial σ V t) = initial (lapSymbols σ) (lapVisited σ V) (lapCounters σ t)` (from `prefix_invariant` and the lap's counting facts; H1 required) give, by induction on i:

```
theorem W_returnTime (σ₀) (hb : BlockAligned σ₀) (i) :
    W σ₀ (returnTime σ₀ hb.finiteRotorSupport i) =
      initial (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) (countersIter i σ₀ zeroCounters)
```

— the actual state at the i-th return time IS the restart at the abstract stage state (symbols exactly modulo 4, head (0, N), visited set, natural-number counters). The finiteness at stage i is `finiteOrigin_iter i σ₀ hb.finiteRotorSupport` and H1 is `stageH1 σ₀ hb i`: nothing is assumed separately at a later return (`W_returnTime_finiteRotorSupport`, `W_returnTime_h1`). Then:

* `returnTime_zero : returnTime 0 = 0`; `returnTime_lt : returnTime i < returnTime (i+1)`; `returnTime_ge : i ≤ returnTime i` (unboundedness from the positive lap lengths).
* `atOrigin_W_returnTime : AtOrigin (W σ₀ (returnTime i))` — the head is (0, N) at every return time.
* `no_return_between : returnTime i < n → n < returnTime (i+1) → ¬ AtOrigin (W σ₀ n)` — through `W_returnTime_add` (the state at `returnTime i + m` is the stage restart run for m steps) and the lap's minimality.
* `returns_complete : AtOrigin (W σ₀ n) → ∃ i, n = returnTime i` — every actual head return is a return time: the sequence is complete, not merely an infinite subsequence (least i with `n < returnTime i`, by `exists_least_nat` and unboundedness).

## 4. The certificate is the actual crossing history (`TurmiteLean/Parity/History.lean`)

```
theorem stageCertificate_eq_history (σ₀) (hb : BlockAligned σ₀) (i) (p) :
    (stageCertificate σ₀ hb i).τ p =
      ⟨(W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters p % 2, _⟩
```

— a conclusion: from the zero initial labels and counters, the stage identity `W_returnTime`, the back-iteration forms `labelsIter_succ'`/`countersIter_succ'` and `lapLabels_eq_counters_mod`, by induction on i (`stageCertificate_τ`). The counters are the move counts of §2; time zero adds no crossing, and `counters_axis_returnTime : (W (returnTime i)).counters axisEdge = i` shows each completed lap contributes its final axis crossing exactly once. `visited_iff_stepped`/`W_visited_iff` give the visited-set interpretation: a cell is visited at time n iff a step was taken at it before n.

Consequences at every return, for the actual symbols and counters: `history_constant_on_curve` (crossing parity constant along every curve of the return's frozen tiling), `history_cell_equation` ((PI): the symbol parity is the sum of the two entry-side crossing parities), `history_origin_label` (the axis count is i, so its parity is i mod 2; `stageCertificate_origin` gives the certificate's origin label `natParity i`), `history_unvisited` (every edge of a cell unvisited at the return has even count), `history_doubly_passed_even` (H1 for the actual symbols). `blank_returns` instantiates the return sequence, the symbol identity, completeness and the history identification at σ₀ = 0. No reflection symmetry is used anywhere.

## 5. Verification evidence

`EVIDENCE=docs/return_induction_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](return_induction_evidence/verify_parity_output.txt)): PASS — root build, the Parity root (fourteen modules), each module compiled with `lake env lean`, the generated statement probe ([theorem_statements.txt](return_induction_evidence/theorem_statements.txt)), 482 audited constants with dependencies only within {`propext`, `Classical.choice`, `Quot.sound`} ([kernel_axiom_audit.txt](return_induction_evidence/kernel_axiom_audit.txt)), no placeholder token in the 16 Lean sources, and the existing `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `sh scripts/verify.sh` also passes ([existing_verify_sh_output.txt](return_induction_evidence/existing_verify_sh_output.txt)) and changes no tracked file. No existing declaration was edited; the four historical evidence directories are byte-identical to the baseline. Toolchain: Lean 4.34.1, Lake 5.0.0, standard library only.

## 6. What is now connected to actual dynamics, and what is not

Connected: for every block-aligned start, the genuine walker's return times exist, are complete, and at each of them the actual symbols equal `lapIter i σ₀`, the visited set `visitedIter`, and the counters `countersIter` from zero; finite rotor support and H1 hold at every return without separate assumption; the propagated certificate's labels are the actual crossing parities, so the manuscript's crossing-parity certificate (THEOREM.md Step 5's τ, M7's class 𝒜 at every return of a block-aligned start) is realised by actual history. In particular every return of a block-aligned start carries a certificate derived from its own history — the premise under which P0′, P1 and the affine decision formulas of the earlier milestones apply.

Not done, and not claimed: the M6 decision-domain extraction (the hypotheses of `node7_formula`/`node11_formula` — decision cells, companion and fossil sites, role incidences — are not yet derived from a configuration), the twin theorem, the anchor algorithm, residual elimination on R (this recurrence result does not resolve M7's residual: it supplies certificates, not the labels of anchor-free curves), trajectory dilation, Addendum 4. The identification of the lap lengths with THEOREM.md's return times uses the walker's own returns (`returns_complete`), so no external return structure remains to be reconciled.
