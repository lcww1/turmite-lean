# Finite rotor support milestone — correspondence report

Status: **COMPLETE within its bounded scope.** Finite rotor support implies a finite origin component (`finiteOrigin_of_finiteRotorSupport`, through finiteness of every curve component, `component_finite_of_finiteRotorSupport`), and it is preserved by the existing lap operation (`finiteRotorSupport_lap`), hence along the iterated lap (`finiteRotorSupport_iter`, `finiteOrigin_iter`). The verification entry point now requires an explicit new evidence destination and refuses the historical ones. Nothing empirical was run.

Branch `lean/finite-rotor-support-2026-10-21` from the reviewed baseline `81a023c`. The instruction is recorded verbatim in [finite_rotor_support_instruction_verbatim.md](finite_rotor_support_instruction_verbatim.md) (received 2026-10-21, 11:29 BST; the author's preceding "push it" was interrupted before any push and nothing was pushed). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched.

## 1. Definitions

`TurmiteLean/Parity/FiniteSupport.lean`:

* `FiniteRotorSupport σ := FinitePorts {x : Cell // rotorOf (σ x) = .right}` — finiteness of the R-rotor cells in the existing finite-carrier form (an exhaustive list). It is weaker than finite symbol support: the symbol 1 has rotor L and is not restricted.
* `allLeft : Configuration := rotorConfiguration (fun _ => .left)` — the all-L configuration through the existing checkerboard-twisted table: an even cell carries `neSw`, an odd cell `nwSe`; not a spatially constant tile.
* `rightCells h : ExchangedCells` — the R-rotor cells of a finitely supported field as a duplicate-free list (`dedup`, with `mem_dedup` and `dedup_nodup`), with `rightCells_contains : (rightCells h).Contains c ↔ rotorOf (σ c) = .right` (exact).

`TurmiteLean/Parity/LapPreservation.lean`: `exchangedCells σ hfin : ExchangedCells` — the exchanged cells of a lap under a finite origin component, with `exchangedCells_contains : (exchangedCells σ hfin).Contains c ↔ Exchanged σ c` (exact). The existing `lapSymbols`, `OnGamma`, `visitCount`, `Exchanged` and `FiniteOrigin` are unchanged.

## 2. Finite origin components (proved)

THEOREM.md Step 2's argument on the existing machinery:

1. `oddColour_neighbour : oddColour (neighbour c s) = !oddColour c` (checkerboard alternation, from an integer parity lemma `decide_parity_flip`).
2. `allLeft_power_four : allLeft.curveGraph.power 4 p = p` — every frozen orbit of the all-L configuration has period four (the four-arc loop around a lattice vertex), by finite case analysis over the cell's colour and the side with the neighbour cells kept symbolic; `allLeft_component_finite : FinitePorts {q // allLeft.CurveConnected p q}` lists a component by its two Q-orbits (the existing `connected_iff_two_orbits` and `orbit_iff_period_representatives` with period 4).
3. `allLeft_terminates F : SegmentExtraction.Terminates allLeft F` for every exchanged set — the reconstruction machinery's termination hypothesis, derived through the existing `finite_affected_implies_termination` from the all-L finiteness; it is not assumed.
4. `switch_allLeft_eq_tiling h : (rightCells h).switchConfiguration allLeft = tiling σ` and `agree_allLeft` (the two configurations agree off the R-rotor cells).
5. `component_finite_of_finiteRotorSupport (h : FiniteRotorSupport σ) (p) : FinitePorts {q // (tiling σ).CurveConnected p q}` — the affected/unaffected case split is explicit: if the component of `p` meets a switched cell, the existing `TruchetOrientation.component_finite` (with `allLeft`, `tiling σ`, the termination of step 3 and the agreement of step 4) gives finiteness, transported along connectivity (`finitePorts_component_transport`); if it avoids every switched cell, it is a component of `allLeft` by the existing `unaffected_iff_avoids`, `unaffected_switch_iff` and `unaffected_new_path_old`/`unaffected_old_path_new`, hence finite by step 2.
6. `finiteOrigin_of_finiteRotorSupport (h : FiniteRotorSupport σ) : FiniteOrigin σ` — the instance at `axisEdge`, the hypothesis of `one_lap_realisation`.

No H1, certificate, block alignment, reachability, reflection symmetry or termination of `tiling σ` is assumed anywhere in this chain.

## 3. Preservation by laps (proved)

* `originCell_iff : (∃ s, OnGamma σ ⟨x, s⟩) ↔ 0 < visitCount σ x` — the cells of the origin curve are exactly the cells of positive visit multiplicity.
* `originCells_finite (hfin : FiniteOrigin σ) : FinitePorts {x // 0 < visitCount σ x}` — the origin cells form a finite set (exact set, from the component's half-edge list).
* `rotor_right_lap : rotorOf (lapSymbols σ x) = .right → rotorOf (σ x) = .right ∨ 0 < visitCount σ x` — the support containment: a cell off the origin curve has visit multiplicity zero and keeps its symbol (`untouched_symbol`), hence its rotor. The union "initial R-rotor cells ∪ origin cells" is a covering set of the R-rotor cells after the lap, not claimed exact.
* `finiteRotorSupport_lap : FiniteRotorSupport σ → FiniteRotorSupport (lapSymbols σ)` (through `finitePorts_mono`, `finitePorts_or` and §2); `finiteRotorSupport_iter k`, `finiteOrigin_iter k` for the iterated lap.
* `exchanged_finite (hfin) : FinitePorts {x // Exchanged σ x}` (exact set: the exchanged cells lie on the origin curve, `not_exchanged_of_zero`); `exchangedCells` and `tiling_lap_eq_switch : (exchangedCells σ hfin).switchConfiguration (tiling σ) = tiling (lapSymbols σ)` — the lap's tiling change is an exact `ExchangedCells` switch, connecting the lap to the archived reconstruction results.

No H1 and no certificate is introduced in this section.

## 4. The verification-path correction

`scripts/verify_parity.sh` no longer defaults to the historical `docs/parity_certificate_evidence`. It now requires `EVIDENCE` (usage: `EVIDENCE=docs/<milestone>_evidence sh scripts/verify_parity.sh`), stops with a clear message before creating directories, building, regenerating or writing anything when it is unset, and refuses `docs/parity_certificate_evidence` and `docs/one_lap_realisation_evidence` (with or without a trailing slash) as destinations. Both behaviours were verified ([path_checks.txt](finite_rotor_support_evidence/path_checks.txt): exit status 2 in all three refused cases, the tree unchanged); the explicit new destination produced the evidence of §5. The two historical evidence directories are byte-identical to the baseline (`git diff --stat HEAD` over both is empty); the historical reports and their instructions are preserved as historical text. The correction is confined to the script's preamble and the one Python read of the audit path.

## 5. Verification evidence

`EVIDENCE=docs/finite_rotor_support_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](finite_rotor_support_evidence/verify_parity_output.txt)): PASS — root build, the Parity root `TurmiteLean.Parity.All` (twelve modules), each module compiled with `lake env lean`, 236 named declarations ([theorem_statements.txt](finite_rotor_support_evidence/theorem_statements.txt)), 412 audited constants with dependencies only within {`propext`, `Classical.choice`, `Quot.sound`} ([kernel_axiom_audit.txt](finite_rotor_support_evidence/kernel_axiom_audit.txt); `FiniteRotorSupport` itself depends on no axiom), no placeholder token in the 14 Lean sources, and the existing `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `sh scripts/verify.sh` also passes ([existing_verify_sh_output.txt](finite_rotor_support_evidence/existing_verify_sh_output.txt)) and changes no tracked file. Prior proof meanings are unchanged: no existing declaration was edited; the two earlier Parity milestones' modules are untouched and their evidence directories byte-identical. Toolchain: Lean 4.34.1, Lake 5.0.0, standard library only.

## 6. Remaining bridge to recurrence

What the new results give the later return-induction milestone: `one_lap_realisation` needs `FiniteOrigin` and H1 at a configuration; `finiteRotorSupport_lap` shows that if the lap is realised, finite rotor support — hence `FiniteOrigin` at the next configuration — persists, so the finiteness side of the hypotheses propagates along every realised lap without further assumption (`finiteOrigin_iter`). The H1 side propagates along the certificate (`Certificate.propagate`, `Certificate.h1`). Not done here, and not claimed: the induction over all actual returns (combining `one_lap_realisation` with `finiteRotorSupport_lap` and `propagate` at every return), the identification of the propagated certificate with the walker's actual crossing-count history at every return, recurrence from block-aligned starts (that a return exists at all is the content of `one_lap_realisation`'s conclusion under its hypotheses, but the hypotheses at the start — finite rotor support of the initial field, e.g. the blank field, and H1 — must be supplied), M6 decision-domain extraction, the twin theorem, the anchor algorithm, residual elimination on R, Addendum 4.
