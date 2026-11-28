# M2: verifier repairs and terminal companion contact

Branch `lean/m2-verifier-repair-terminal-contact-2026-11-28`; baseline `e14d1e050bdf68f26353d0e9126cb086118ac3bc` (branch `lean/m2-plateau-terminal-sliding-2026-11-27`), toolchain `leanprover/lean4:v4.34.1`.

## Summary

Both findings on `scripts/verify_parity.sh` were reproduced on the baseline and repaired. The destination guard now refuses every destination beneath an existing evidence archive (rules R1–R3) and a reserved name in any letter case; the terminal-sliding audit validation accepts Lean's private records and checks every record completely (V1–V5). Every control expectation was met (guard: 422 runs, 220 expectations; audit: 38). The one production run passed; its thirteen outputs are byte-identical to the baseline's (36 signatures, 96 records). The paper audit is inconclusive: no case is excluded. New paper deductions, not kernel-checked: the witness lies in the M6 node-7 (ρ = 3) or node-11 (ρ ≥ 4) domain at both returns, with δ = 0 on its companion arc and δ = 1 on the other; the +2 failure is equivalent to the mask meeting those domains; for odd ρ ≥ 5 the witness is no first-contact cell. First unsupported implication: BlankReturnDataEq u v ⟹ h_u(K) = h_v(K).

## Part A — the verifier

### A1 The two findings, reproduced on the baseline

Finding 1: `At the baseline, the guard refuses the existing docs/m2_plateau_terminal_sliding_evidence directory itself but accepts a fresh child of it.`[C:13] In a disposable replica (stand-in archives, shimmed `lean` and `lake`; `Never test a write against a real historical archive.`[C:17]) the baseline accepted, with exit status 97, creating the destination and its `toolchain.txt` inside the directory it should protect, with a non-empty shim log: a child, a deeper child and a new name in the archive's `process/` (g03–g05), five aliases (g06a–e), three letter-case forms (g07), two unlisted `_evidence` archives (g09), a child of an ordinary directory holding `toolchain.txt` (g10), and children of archives its own first runs had created (g13). Log: `regression/guard_controls_log.txt`.

Finding 2: `Its shell-side validator rejects Lean’s printed _private.… names because it expects a public namespace prefix.`[C:21] Control PRE ran the baseline's final check block, extracted byte for byte, on a full run's outputs in an isolated copy holding a private fixture theorem. It failed with `AssertionError: '_private.TurmiteLean.Highways.PlateauTerminalSliding.Terminal.0.TurmiteLean.Highways.PlateauTerminalSliding.vrc_fixture_private' does not depend on any axioms`. On derived audits the same block accepted a payload `[sorryAx, [propext]` (97 records) and a duplicated record (98 records): it reads only what follows the last `[` and has no duplicate check. Log: `regression/private_audit_controls_log.txt`.

### A2 The guard as repaired

Kept: the resolution; the refusal of a destination outside `docs/` or equal to it; the 80 reservations with their messages (the list unchanged and closed); the refusal of an existing destination, dangling symlinks included; exit status 2 and the message form; every check before `mkdir`, tools, builds and evidence writes.

Added after the loop over the reservations: each existing directory P strictly between `docs/` and the resolved destination is an existing evidence archive, and the destination is refused, when (R1) P is the same directory as an existing reserved one (`os.path.samefile`: a letter-case alias is caught), (R2) its name ends in `_evidence`, ignoring case, or (R3) it directly holds `toolchain.txt`, the first file the verifier writes into every accepted destination. R2 and R3 protect archives completed after the list was closed, yesterday's included. Added after the existing-destination check (the session's lines): a destination whose resolved path, case-folded, is a reserved name or lies beneath one is refused, even where that directory does not exist. The rule is documented in the header comment and at the code (`verifier_diff.txt`: 4 hunks, +63/−6).

| Group | Cases (number) | Baseline → repaired |
|---|---|---|
| g01 | `EVIDENCE` unset or empty (2) | R → R |
| g02 | archive root: plain, trailing slash, dot path, absolute (4) | R → R |
| g03–g05 | child; deeper child; new name in a subdirectory (3) | A → R |
| g06 | two symlink and three dot-segment aliases (5); dangling symlink to the child (1) | A → R; R → R |
| g07 | letter case: the new archive, two reserved archives (3) | A → R (g07c by R1 alone) |
| g08 | the 80 reserved names, root and child (160); a removed stand-in, root and child (2) | R → R |
| g09 | unlisted `_evidence` archives (2) | A → R (R2) |
| g10 | ordinary name holding `toolchain.txt` (1) | A → R (R3) |
| g11 | outside `docs/` (2), `docs`, `docs/..`, existing directory, file, symlink, dangling symlink (8) | R → R, same standard error |
| g12 | fresh: under `docs/`, four similar siblings, ordinary parent, new parent chain (7) | A → A |
| g13 | lifecycle, three sequences (18 runs) | first runs and a fresh sibling A in both; then each child A → R |
| g14 | removed reserved name in another letter case, root and child (2) | A → R |
| g15 | existing reserved root in another letter case (1) | R → R |
| g16 | reserved name extended without a separator, other case (1) | A → A |

Commission cases: archive root g02; children g03, g04; aliases g06; similar sibling g12; lifecycle g13; prior archive g08; outside `docs/`, existing and dangling destinations g11. Each refused case had exit status 2, an empty shim log and an unchanged replica (names, types, sizes, link targets, hashes). Run of record 2026-11-28 14:12:12–14:12:43 UTC: 422 verifier runs, 220 expectations met, 0 not met. The Phase 1 run, before g14–g16 and the letter-case lines, met all 216 in 418 runs; on the 414 (case, version) pairs common to both, the runs agreed (`regression/compare_v1_v2_log.txt`).

### A3 The validation as repaired

`scripts/plateau_terminal_sliding/KernelAudit.lean` is not changed: its inventory by defining module decides which constants are audited (`Keep the defining-module inventory authoritative.`[C:21]). Only the terminal-sliding check of the final Python block changed: (V1) every line is one complete record; (V2) its name has no space and is a public constant of the stage's namespace, as before, or a private constant of a stage module as Lean prints it, with no spelling imposed after Lean's separator; (V3) a payload is parsed completely, with no bracket inside, no repeated item and only `propext`, `Classical.choice` and `Quot.sound`; (V4) no name occurs in two records; (V5) each of the 28 required names is a record's name. The pattern was fixed from the record Lean printed in the observation run (its name is quoted in A1), private prefix, defining module, Lean's separator `0` and declaration name: `TurmiteLean\.Highways\.PlateauTerminalSliding\.[^ ]+|_private\.TurmiteLean\.Highways\.PlateauTerminalSliding\.[^ ]+\.0\.[^ ]+`. The other five stages' checks, patterns included, are not changed (`Keep unrelated audit stages and historical outputs stable.`[C:21]).

### A4 The controls for finding 2

Run of record 2026-11-28 14:13:06–14:20:22 UTC in an isolated copy (392 files; Lake's build directory cloned copy-on-write; fixtures only there): 38 expectations met, 0 not met.
- P+U, full run (209.0 s): `verify_parity: PASS`; the audit is the 96 baseline records plus two fixture records, the private one in its `_private.` form; no record for a theorem named in the stage's namespace but defined in an unrelated module; the statements are the 36 baseline blocks plus the public fixture's; the other eleven outputs are byte-identical to the baseline's.
- PRE: the baseline block rejects Lean's own private record (A1).
- N3a (a record cut after its name), N3b (payload `[sorryAx, [propext]`), N3c (an empty line), N3d (a duplicated record): rejected by V1, V3, V1 and V4, each quoting the line.
- M (only the private record's status replaced by a payload `[sorryAx]`): rejected by V3.
- N1, full run (205.3 s), an axiom in an unrelated module used by a private stage theorem: exit 1, `V3: empty item or item outside the allowlist`, quoting the private record with payload `[vrc_fixture_forbidden]`; no PASS.
- N1b, an axiom in a stage module: the unchanged inventory aborts ("Unproved project declaration").
- N2, a required target renamed: `V5: required target missing from the audit: TurmiteLean.Highways.PlateauTerminalSliding.terminal_sliding`.
- PA, a private definition with generated auxiliaries: four new records, among them `._proof_1` and `._proof_2` under the private name; all accepted (100 records).

The Phase 1 run (13:46:59–13:54:29, before PA) met its 33 expectations. No control feeds a hand-written name to a second pattern, as the commission requires.

### A5 The production run

The repaired script (sha256 `c01c5d6543ecc687d1cf3a8600c22b6aa51c6e0f0da570bb448a459f8e532c8e`, 432 lines) was placed by one `cp` and run once, between the clock readings 14:21:43 and 14:25:32 UTC, into the fresh `docs/m2_verifier_repair_terminal_contact_evidence/`: `verify_parity: PASS`, 258 "Compiled" lines, no line containing "warning" or "error"; its output (`verify_parity_output.txt`, 1,181 lines) is byte-identical to the baseline's. `Compare all 13 baseline outputs byte for byte with docs/m2_plateau_terminal_sliding_evidence/ (the toolchain record and six signature/audit pairs).`[C:25] All thirteen are identical by `cmp` and sha256; counted from the files, the terminal-sliding pair holds 36 signature blocks and 96 records, none beginning `_private.`. Afterwards all tracked files but the verifier (6,953) were unchanged; nothing was staged (`after_run_checks_output.txt`: 23 checks, all ok).

### A6 Limits and open points

- The first-contact stage keeps the same public-only pattern (baseline line 320), which would reject a private first-contact declaration; none exists today (the run passed).
- V2 still rejects a public record whose name lies outside the stage's namespace although the inventory would select it by its module, as the baseline did; no control covers it.
- The Parity stage is unchanged; the session describes its inventory as selecting by name prefix (its generator was not reread here).
- An existing ancestor that is a file is not examined (R1–R3 look at directories); by the code the run then stops at `mkdir -p` under `set -eu` (baseline lines 158 and 86): an inference, not a control.
- The letter-case lines over-refuse (observations O1, O2 of the subagent's review): on a case-sensitive volume a variant in another case is a different name, and `casefold` maps `ß` to `ss`, `ſ` to `s` and the Kelvin sign to `k`.
- The subagent's two WORDING findings on the session's lines (V2L-1: the header omits "or a path beneath one"; V2L-2: "another spelling" stands for a spelling that differs only in letter case) are not applied: the script would differ from the one that made the production run.
- The session decided not to add yesterday's archive to the list; R2 and R3 protect it (g03–g06, g07a).

Who decided what: the specifications G and V, the choice of an inline validation, the list left at 80 entries, the added cases g14–g16 and PA, and the letter-case lines are the session's; the implementation of G and V, the control scripts and every run are the subagent's.

## Part B — the paper audit

### B0 Setting and status words

`Write M = returnMask u v, δ = labelDifference u v and σ_r = lapIter r Parity.blank.`[C:31] h_r = `historyParity Parity.blank blank_blockAligned r` is the actual label at the r-th return, a crossing count mod 2 (`counters p % 2`[M2:TurmiteLean/Parity/DecisionDomains.lean:271]); T_r, Γ_r and c_r are the tiling, origin curve and visit count of σ_r; Comp(r) is the cell set of the lap-r companions. Throughout: u < v odd, BlankReturnDataEq u v, FirstSinglePass u v ρ, ¬ BlankReturnDataEq (u+2) (v+2). KT: an inherited kernel-checked theorem (statement line quoted). EP: an earlier paper deduction (report line quoted). NP: a new paper deduction, not kernel-checked, marked "both" (the subagent's blind pass and the session's note, independently), "subagent", or "session, checked by the subagent in Phase 4" (below: "session, checked"). OPEN: not derived.

### B1 Premises

- KT `theorem terminal_sliding (i j : Nat)`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:187] yields the pair from any ordered odd collision (`n = 0 permitted`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:21]); only the pair's own hypotheses are used (`Do not assume a predecessor.`[C:31]). KT `theorem terminal_alternatives (i j τ : Nat)`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:63]: under terminality, ρ = 3 and some mask cell lies on a lap-(u + 2) companion, or `(4 ≤ τ ∧ ∃ x, returnMask i j x ∧ CompanionCell (lapIter (i + 3) Parity.blank) x) := by`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:67]. By KT `theorem slide_requires_five`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Slide.lean:72] every collision with ρ ≤ 4 is terminal.
- KT original_mask_avoids_K2, `∀ x, returnMask i j x → ¬ K2 Parity.blank i x := by`[M2:TurmiteLean/Highways/PlateauTerminalSliding/ShiftedData.lean:257]; with the symmetric premise (blankReturnDataEq_symm, parity_add_comm) the mask also avoids K2_v (NP, subagent).
- The record at u (KT stageRecord): `F1 := Exchanged (lapSymbols σ)`[M2:TurmiteLean/Parity/StageRecord.lean:42], and `π := fun x => parity (σ x.val)`[M2:TurmiteLean/Parity/StageRecord.lean:45] on Π_u, the lap-(u + 1) companion cells off Γ_u and Γ_{u+1}.
- The shadow (KT): `lapIter (j + k) Parity.blank = toggleOn (lapIter (i + k) Parity.blank) (returnMask i j)`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:72] for k ≤ ρ, with equal visit counts; zero_below, `visitCount (lapIter (i + k) Parity.blank) x = 0`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:99] on M for k < ρ; `labelDifference (i + k) (j + k) = labelDifference i j`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:242] for k ≤ ρ + 1.
- KT contact_cell_on_companion gives `CompanionCell (lapIter (i + (τ - 1)) Parity.blank) x ∧`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:91] at every contact cell; F1_witness, pi_witness and shifted_pi_ne hold as the commission words them; `The theorem leaves its identity relative to the eventual first-contact cells open.`[C:41]

### B2 The witness, three cases

Unpacking (KT definitions): AttachedAt is `visitCount σ x = 1 ∧ Exchanged σ x ∧ ¬ OnGamma σ ⟨x, u⟩`[M2:TurmiteLean/Parity/Companions.lean:31], OnCompanion `∃ x u, AttachedAt σ x u ∧ (tiling σ).CurveConnected ⟨x, u⟩ p`[M2:TurmiteLean/Parity/Companions.lean:35]: a mask cell x on a lap-r companion names a half-edge ⟨x, s⟩, a site y and a side w of y's other arc, connected in T_r, the attaching lap's tiling. x ∈ M means `δ ⟨x, (entryPair (oddColour x)).1⟩ ≠ δ ⟨x, (entryPair (oddColour x)).2⟩`[M2:TurmiteLean/Parity/AdmissibleChange.lean:79].

Every offset below ρ (NP; session, checked; at the offsets 2 and 3, both). For k < ρ both histories have the same lap-(u + k) companions, by KT onCompanion_toggleOn, whose hypothesis `(hT : ∀ x, T x → visitCount σ x = 0) :`[M2:TurmiteLean/Parity/ComponentToggle.lean:266] is zero_below, in the same tiling (KT tiling_toggleOn). For a mask cell x on one of them: (a) y ≠ x and y ∉ M, as c_{u+k}(y) = 1; (b) ⟨x, s⟩ is off Γ_{u+k} (KT not_gammaCell_iff: count 0); (c) x keeps its tile through the laps u, …, u + k − 1 (KT `theorem iter_tile (k : Nat)`[M2:TurmiteLean/Parity/Transport.lean:140]) and δ is constant on the arcs of T_u (`arc_constant : ∀ p, δ ((tiling σ).internal p) = δ p`[M2:TurmiteLean/Parity/AdmissibleChange.lean:67], by KT labelDifference_admissible), so, δ being 0 on the companion (B3), the companion runs on x's δ = 0 arc and the other arc carries δ = 1; (d) such a companion meets no cell with both arcs in supp δ and meets a mask cell once.

ρ = 3. A contact cell x (`returnMask i j x ∧ visitCount (lapIter (i + k) Parity.blank) x = 1`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:53], k = 3) satisfies `passCount σ₀ (i + 3) y = 1 ∧ ¬ GammaCells σ₀ (i + 2) y ∧ ¬ K2 σ₀ i y`[M2:TurmiteLean/Parity/DecisionDomains.lean:190] at u (NP, both) and at v (NP, subagent). Its role arc, its Γ_{u+3} arc, lies on a lap-(u + 2) companion (KT gamma_lap_arc_on_companion); KT node7_role_history, `historyParity σ₀ hb i ⟨y, a⟩ = 0 := by`[M2:TurmiteLean/Parity/DecisionAnchor.lean:76], at u and v gives δ = 0 there and δ = 1 on the other arc (NP, both), agreeing with EP `each is passed once, on its δ = 0 arc, its other arc lying on an original component K_x of supp δ`[M2:docs/m2_plateau_first_contact_report.md:51].

ρ = 4. A contact cell x lies on a lap-(u + 3) companion; `def Node11Domain (i : Nat) (z : Cell) : Prop := PiDomain σ₀ (i + 2) z ∧ ¬ K2 σ₀ i z`[M2:TurmiteLean/Parity/DecisionDomains.lean:193] holds at u (NP, both) and at v (NP, subagent); KT node11_role_history, `historyParity σ₀ hb i ⟨z, f⟩ = 1 := by`[M2:TurmiteLean/Parity/DecisionAnchor.lean:86], gives δ = 0 on the fossil arc f and δ = 1 on the other (NP, both); the pass at u + 4 runs along f (NP, subagent).

ρ ≥ 5. The same for the second alternative's x, untouched through lap u + ρ − 1, without the contact clause (NP, both; see B6).

The curve K (NP, subagent): the T_u curve through x's other arc. KT `theorem AdmissibleChange.constant_on_connected`[M2:TurmiteLean/Parity/AdmissibleChange.lean:146] gives δ = 1 on K; the zero fields (gamma_zero, next_gamma_zero, companion_zero, unvisited_zero) forbid K every cell of Γ_u, Γ_{u+1}, Comp(u + 1) and every unvisited cell.

### B3 The label test

(L) (NP; session, checked). For every r and every half-edge p with OnCompanion σ_r p, h_r p = natParity (r + 1); no collision hypothesis. The stage certificate, KT `Certificate (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) (originIter i 0) :=`[M2:TurmiteLean/Parity/Returns.lean:175], carries the actual labels (KT `theorem stageCertificate_eq_history`[M2:TurmiteLean/Parity/History.lean:109]) and, by `originIter k o = o + natParity k`[M2:TurmiteLean/Parity/Transport.lean:87] and a cast (`def castOrigin`[M2:TurmiteLean/Parity/Certificate.lean:92]), the origin label 1 at odd and 0 at even r. At the site, KT `theorem companion_label (C : Certificate σ V 1)`[M2:TurmiteLean/Parity/Decision.lean:36] gives `C.τ ⟨x, u⟩ = 0`[M2:TurmiteLean/Parity/Decision.lean:37] and KT `theorem fossil_label (C : Certificate σ V 0)`[M2:TurmiteLean/Parity/Decision.lean:51] gives `C.τ ⟨x, u⟩ = 1`[M2:TurmiteLean/Parity/Decision.lean:52], under exactly AttachedAt's conditions; KT `theorem constant_on_connected`[M2:TurmiteLean/Parity/Certificate.lean:48] carries the value along T_r. For even r the cast needs originIter r 0 = 0, which the files read do not name (the odd case is originIter_odd).

Under the collision (NP; session, checked; at k = 2 and 3, both). For k < ρ, (L) at u + k and at v + k, of equal parity, gives equal labels on the common companions, so δ = 0 there (labelDifference_shift). At the untouched x, KT `theorem historyParity_blank_const_off_gamma`[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:69] transports this to the original return: h_u⟨x, s⟩ = h_v⟨x, s⟩ = natParity k; on the other arc h_u = λ and h_v = λ + 1, λ not forced. **The transported requirement is the same in both histories; nothing is incompatible** (NP, both); it only selects the arc (`membership of the cell alone does not select the δ = 1 arc.`[C:43]). KT node7_history_blank (the parity at u + 3 is h_u⟨x, b⟩) and KT node11_history_blank (the parity at u + 2 is 1 + h_u⟨x, b⟩), b a side off the role arc, at u and at v give parities at x that differ by δ(K) = 1, as the toggle on M requires (NP, subagent); read the other way, they derive δ = 1 at b from the toggle (parity_toggleOn), and at ρ = 3 from exchange_decisions_opposite with node7_exchange_history (NP; session, checked). No persistence is used (NP, both): every comparison is in one tiling at one offset; `Confinement is one-way.`[C:45]

### B4 The decision domains

The witness of each case lies in its domain at u (both) and at v (subagent), established for these witnesses only: at ρ = 3 the mask has count 1 at the contact cells at u + 3, so the lap-(u + 3) and lap-(v + 3) companions are not known to agree there.

(T) (NP; session, checked). For odd u, v with BlankReturnDataEq u v and FirstSinglePass u v ρ: ¬ BlankReturnDataEq (u+2) (v+2) holds exactly when some mask cell lies in Node7Domain blank u or Node11Domain blank u.
- (⟹), through terminal_alternatives. If ρ = 3, the existence clause `(∃ x, SinglePass i j τ x)`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:58] gives a contact cell, off Γ_{u+2} (KT `¬ GammaCell (lapIter (i + 2) Parity.blank) x`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:112]) and off K2_u (original_mask_avoids_K2), both from the data alone: node 7. If 4 ≤ ρ, the alternative's x is also off Γ_{u+3} (zero_below): node 11.
- (⟸) Node 7: c_{u+3}(x) = 1 is a single pass at offset 3, so minimality gives ρ ≤ 3 and KT `(hτ : FirstSinglePass i j τ) : 3 ≤ τ := by`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:169] gives ρ = 3; KT two_step_slide_iff, whose right side is `4 ≤ τ ∧ ∀ x, returnMask i j x → ¬ CompanionCell (lapIter (i + 3) Parity.blank) x) := by`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Slide.lean:59], then denies the slide. Node 11: x on a lap-(u + 3) companion falsifies that right side for every ρ. No other clause of the domains is used.

The order u < v enters only through firstSinglePass_exists, which supplies ρ under `(hij : i < j)`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:139].

### B5 Which record sees the witness, and what carries back

NP from KT (subagent; the conclusions also in the session's note):
- ρ = 3: R_{u+1} sees x in π (shifted_pi_ne at k = 1; an even-indexed pair); R_{u+2} in F1, lap u + 3 exchanging x exactly when h_u(K) = 1, resp. h_v(K) = 1 (KT node7_exchange_history); R_{u+3} in F0; the rotors at u + 4.
- ρ = 4: R_{u+2} in π, π_{u+2}(x) = 1 + h_u(K), resp. 1 + h_v(K); R_{u+3} in F1; R_{u+4} in F0.
- ρ ≥ 5: R_{u+2} in π with these values; later records OPEN.

At u + 2 the witness anchors the T_{u+2} curve through its other arc, by anchor (B2) of `Anchors.lean` for ρ = 3 (KT `theorem anchor_next_gamma_other`[M2:TurmiteLean/Parity/Anchors.lean:102]) and anchor (B3) for ρ ≥ 4 (KT `theorem anchor_fossil_other`[M2:TurmiteLean/Parity/Anchors.lean:155]); the anchored label is h_u(K) at the untouched x and differs between the histories: the terminal failure.

Nothing carries the bit back to R_u (NP, both; the argument is the subagent's). K passes no cell of K2_u, so π, F0 and F1 say nothing about K; both companion-arc fields carry δ = 0; N is the visited set. K passes no anchor cell at u (B2), and anchor (E) needs `the traced curve K contains BOTH arcs of the cell`[M2:TurmiteLean/Parity/DecisionAnchor.lean:7], but K holds no role arc of a cell in a domain at both returns, and a domain at one return fixes no value by the data. The node formulas reach back only to h_u(K), which is not part of `def BlankReturnDataEq (i j : Nat) : Prop :=`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:57]: **no separate actual-history contradiction** (NP, both).

### B6 The witness and the first-contact cells

NP (session, checked). A mask cell x has exactly one δ = 0 arc (M x and arc constancy); its class cl(x) is h_u there (= h_v). By B3, x on a lap-(u + k) companion with k < ρ has cl(x) = natParity k. A first-contact cell (SinglePass u v ρ x) keeps its tile up to u + ρ; its Γ_{u+ρ} arc is its δ = 0 arc (KT `OnGamma (lapIter (i + k) Parity.blank) q → labelDifference i j q = 0`[M2:TurmiteLean/Highways/PlateauFirstContact/Bounds.lean:95], k ≤ ρ) and carries the origin label natParity (u + ρ) (KT `theorem gamma_label`[M2:TurmiteLean/Parity/Propagation.lean:37]), unchanged since u: cl(x) = natParity (ρ + 1). So the contact cells are of class 0 when ρ = 3; for ρ ≥ 4 every mask cell on a lap-(u + 3) companion is of class 1; a contact cell is of class 1 exactly when ρ is even. **For odd ρ ≥ 5 the terminal witness is not a first-contact cell.** For even ρ ≥ 6 the class does not separate them (OPEN); for ρ = 4 the contact cells are witnesses (KT contact_cell_on_companion).

### B7 The missing implication, its tests, circularity

First unsupported implication (OPEN; both): BlankReturnDataEq u v ⟹ h_u(K) = h_v(K), which would contradict δ(K) = 1. It is not established: K passes no anchor cell at u (`These are sufficiency results: a curve without a recognised anchor is simply not decided here.`[M2:TurmiteLean/Parity/Anchors.lean:28-29]), and the label is anchored only from u + 2, through the record whose equality terminality denies.

Tests (NP, subagent). By EP `δ(q) is the parity of the number of laps i, …, j − 1 whose origin curve contains the half-edge q`[M2:docs/m2_plateau_first_contact_report.md:59], x's δ = 1 half-edges lie on an odd number of Γ_r with u < r < v, none with r ≤ u + ρ (zero_below and B6's KT): a count of passes, with no bearing on h_u(K). The plateau bounds, EP `j − i ≥ τ + 2 + [τ odd] ≥ 6`[M2:docs/m2_plateau_first_contact_report.md:59] and `b_m − j ≥ τ + 1 + [τ odd]`[M2:docs/m2_plateau_first_contact_report.md:57], bound indices only. The most promising route, an anchor on K at u, is closed: anchors (B1)–(B3) and (C) need a cell of Γ_u, Γ_{u+1}, Π_u or an unvisited cell on K, which admissibility forbids; (E) needs a role arc on K.

Circularity (NP, both): no step assumes injectivity or determination. The implication for every terminal witness would, as `ruling out all terminal collisions would settle odd blank-return data injectivity`[C:51], settle `def OddBlankReturnDataInjective : Prop :=`[M2:TurmiteLean/Parity/ReturnDataInjectivity.lean:47]; it is no premise.

### B8 Verdicts

- **ρ = 3: no exclusion.** New necessary condition (NP), for every contact cell x: the node-7 domain at u and v; δ = 0 on its Γ_{u+3} arc, its lap-(u + 2) companion arc, δ = 1 on the other; class 0; K off Γ_u, Γ_{u+1}, Comp(u + 1) and the unvisited cells; lap u + 3, resp. v + 3, exchanges x exactly when h_u(K), resp. h_v(K), is 1. Stop: B7's implication.
- **ρ = 4: no exclusion.** For every contact cell x: the node-11 domain at u and v; δ = 0 on its fossil arc, its Γ_{u+4} arc, δ = 1 on the other; class 1; K as above; π_{u+2}(x) = 1 + h_u(K), π_{v+2}(x) = 1 + h_v(K). Same stop.
- **ρ ≥ 5: no exclusion.** For every mask cell on a lap-(u + 3) companion: as for ρ = 4 without the Γ_{u+4} clause; untouched through lap u + ρ − 1; for odd ρ not a first-contact cell, for even ρ OPEN. Same stop.
- **Overall: inconclusive** (`An inconclusive audit is a valid outcome.`[C:51]). The contact adds no obstruction. Beyond the terminal alternatives and bounds it adds which arc carries δ = 1, the M6 domains at both returns, the equivalence (T) and the class separation for odd ρ; it excludes no family. This is a local configuration consistent with every constraint examined in both histories; no occurrence on the blank trajectory is shown or excluded, and whether a collision exists stays OPEN.

### B9 Candidates for formalisation (prose; no Lean written)

- terminal_witness_decision (subagent): under B0's hypotheses some mask cell x satisfies ρ = 3, Node7Domain at u and v and δ = 0 on its Γ_{u+3} arc, or 4 ≤ ρ, Node11Domain at u and v and δ = 0 on its lap-(u + 3) companion arc; in both, δ = 1 at every side off that arc. Dependencies: the KT of B1–B2.
- F1 (session, checked): `∀ r p, OnCompanion (lapIter r Parity.blank) p → historyParity Parity.blank blank_blockAligned r p = natParity (r + 1)`. It should elaborate as written where `TurmiteLean.Parity` is open (explicit binders advised). Dependencies: those of (L), plus the new even-r cast.
- F2 (session; amended in Phase 4): for odd u, v, BlankReturnDataEq u v, FirstSinglePass u v ρ, k < ρ, returnMask u v x and OnCompanion (lapIter (u + k) Parity.blank) ⟨x, s⟩: labelDifference u v ⟨x, s⟩ = 0, historyParity Parity.blank blank_blockAligned u ⟨x, s⟩ = natParity k, and labelDifference u v ⟨x, b⟩ = 1 whenever b ≠ s and b ≠ (tiling (lapIter (u + k) Parity.blank) x).mate s. The note's form (an ellipsis, "b off the arc of s", no binders) would not elaborate. Dependencies: F1 and the KT of B2–B3.
- F3 (session; amended): for odd u < v with BlankReturnDataEq u v, ¬ BlankReturnDataEq (u + 2) (v + 2) ↔ ∃ x, returnMask u v x ∧ (Node7Domain Parity.blank u x ∨ Node11Domain Parity.blank u x); an order-free form takes FirstSinglePass u v ρ in place of u < v. Dependencies: those of (T).

## Part C — provenance

What was run, and by whom. Every run of Lean, Lake or the verifier in this milestone was the subagent's; the session states that it "ran no Lean, Lake or verifier command itself in this milestone". Phase 1: the guard matrix (2026-11-28 13:34:16–13:34:51 UTC, 418 runs against shims), an observation run (13:44:59–13:45:14), the private-audit controls (13:46:59–13:54:29, with the full runs P+U in 227.1 s and N1 in 208.1 s). Phase 2: the guard suite (14:12:12–14:12:43) and the comparison with Phase 1; the private-audit suite (14:13:06–14:20:22, P+U 209.0 s, N1 205.3 s); the placement by one `cp` (between 14:20:54 and 14:21:20); the production run (between 14:21:43 and 14:25:32); the after-run checks (14:25:41–14:25:45). The session compared the outputs read-only. Records: `regression/`, `regression/phase1/`, `verify_parity_output.txt`, `verifier_diff.txt`, `after_run_checks_output.txt`, `process/`.

Not rerun: no exporter and no nanoda ran in this milestone (`No new production Lean theorem or historical nanoda rerun is required.`[C:25]); the independent review's figures, including that it `ran pinned nanoda on 3,554 declarations`[C:9], are earlier evidence.

Credits. The session: the briefs, the specifications G and V, the letter-case lines, and the paper note (`process/orchestrator_note_paper.md`) with (L), (C), the class rule, (T) and F1–F3. The subagent: the implementation, the regression scripts, every run, the reviews, the blind pass (`process/paper_pass1.md`) and this text.

Failures, reruns and breaches of the subagent (its logs in `process/`). Phase 1: the status command with two extra arguments (13:17:32); relative git pathspecs in four commands (13:17:32 to 13:38:26, logged 13:48:02); read-only git inside the scripts, an interpretation (logged 13:44:49); the clone limited to Lake's build directory (logged 13:44:49); one look at its own run log (13:48:18); the observation run's script version not archived (logged 13:57:04); a process listing that displayed the session's process (13:57:19). Phase 2: a time not taken from an output, corrected (14:08:31); `cat -A` failed (14:21:20), the check was rerun (14:21:32); a read-only numstat with an extra option (logged 14:27:14). Phase 3: a draft with three wrong citation lines and 3,588 words (14:46:37); three citation reruns (14:47:56, 14:50:02, 14:51:43); one command with a relative repository path (14:33:55 by the session's audit); two `cd` in no-op subshells, breaches of rule 1 (14:51:56, 14:52:30); a failed `shasum -c` (14:52:30), redone (14:52:45). Phase 4: a search rerun after the harness persisted its output (15:03:35); a time not taken from an output, corrected (15:12:41); this text over its word limits at the checks of 15:24:54, 15:28:43, 15:32:39 and 15:37:23, each followed by a shorter version and a rerun; three Edit calls in one message, a breach of rule 2 (logged 15:33:11). Harness displays (other projects' notes, a memory index, environment blocks, notices) were logged and not acted on.

The session's, quoted as stated by the session (its list gives times for item 4 only): (1) "the two-line refusal" in the Phase 1 brief, where the refusal for an unset or empty `EVIDENCE` has three lines; (2) the g06 table entry; (3) a clone of the whole `REPO/.lake`: "The instruction did not fit the directory."; (4) two harness output files of the subagent's own background commands, read at 13:45:25 and 13:54:37, "not counted as its breach"; (5) the two WORDING faults in its lines, "NOT applied"; (6) the note's sentence on the domains of v, "false as a general statement when ρ = 3 for the node-11 domain"; (7) the Phase 3 search hint, "The pass is blind as to the session's note; it is not blind as to that hint."; (8) see above.

Disclosure. The Phase 3 brief told the subagent to look, on its own initiative, for declarations already in the library about a cell in the witness's situation; it found `Decision.lean`, `DecisionDomains.lean`, `DecisionAnchor.lean`, `Anchors.lean` and `ChangeClassification.lean`.

Not claimed. No theorem was added. Part B is a paper audit, not kernel-checked; "kernel-checked" refers only to inherited theorems. Whether a collision exists, and determination on R, remain open.
