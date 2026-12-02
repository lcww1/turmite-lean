# M2: nested archive symlinks and corrections to the K and anchor E paper

Branch lean/m2-nested-archive-symlinks-k-anchor-e-corrections-2026-12-02; baseline commit c03ea00f83c2d42f44735a39f07b6981ace8e0c4 (parent b6363a65edbba1b33ecfabc65a33be55ebb675a9). Evidence: E = docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence/.

## Summary

**The guard.** The focused driver's destination guard knew archive identities only for names directly in docs/. So a link docs/ordinary/deep_link_evidence to an unmarked directory outside docs/ let a destination inside that directory through (the inherited control K17.N2, accepted on both APFS case modes).

**The repair** changes one file. It replaces the one listing of docs/ by a bounded walk of the directories that physically lie under docs/: a directory named *_evidence at any depth, or reached through a link so named, contributes its identity, and the unchanged walk up the chain refuses any destination at or below it.

**The controls** ran on disposable case-sensitive and case-insensitive APFS images: 460 and 458 cases, every expectation met. Against the previous runs, only K17.N2 changed outcome, from accepted to refused. The one production run of the placed driver ended with PASS, and its five outputs equal the Git blobs at c03ea00f byte for byte.

**The corrections.** Five corrections to Part B of the previous report: common data (B5/B10), the valid context at x (B4/B5), reflection and CL3 (B9/B10), the witness at ρ = 4 (B3/B7) and the history swap (B8). Corrected verdict: the implication (H) ⇒ h_u⟨x,b⟩ = h_v⟨x,b⟩ is missing, and no terminal pair is excluded. These are paper results, not kernel-checked.

## Part A — the nested archive symlink guard

### A1 The gap, and the baseline record

In K17.N2 of the previous milestone, docs/ordinary/deep_link_evidence is a directory link to an unmarked directory outside docs/, and the destination docs/ordinary/deep_link_evidence/new was accepted and created in that target on both volumes (r7: docs/m2_focused_archive_guard_component_k_anchor_e_evidence/guard/controls/k17_table_r7.txt). The guard's identity set held only what the names directly in docs/ lead to.

Kept as the baseline record: in r10 the base (the script as committed at c03ea00f, the placed one when r10 ran) again accepts K17.N2 on both volumes, and its outcomes equal r7's candidate's in all 381 (CS) and 380 (CI) r7 cases.

### A2 The repair

One file changes: scripts/plateau_slide_failure/verify_plateau_slide_failure.sh.

**The discovery.** After the stat of the 80 reserved names, the guard walks breadth first the directories that physically lie under docs/, listing each once. Every entry gets an lstat; one whose own name ends in _evidence (that name alone case-folded) also gets a stat through links, and a directory so found, wherever it lies, joins the identity set. The walk descends only into directories by lstat, never twice into one identity, so no link extends it or makes it loop.

**What refuses** (class lookup, every destination): a failed listing; a failed lstat or stat other than ENOENT (a vanished entry is skipped). A dangling _evidence link or an _evidence file gives no identity.

**Preserved byte for byte:** the reserved names, the marker rule, the case-mode query and fallback probe, the unknown-mode rule, the three-valued lookups, the existing-parent requirement, the exclusive mkdir, the refusal form, everything after mkdir, and the walk up the chain.

**Numbers.** v4, placed: 510 lines, 34,919 bytes, sha256 8fc29649…; the base: 475 lines, 31,527 bytes, f593776f…. The change: 4 hunks, 74 lines added, 39 removed (git diff --numstat; E/guard/guard_change.diff). Static checks (E/guard/candidates/c1_static_v4.txt): the same 80 names in order; only comments and the discovery block (lines 288–316) differ; no os.path.exists, lexists, isdir, islink, samefile or os.walk; strict realpath; sh -n exit 0. v4 replaced v3 before any run of record, correcting two comment passages (8 lines); the guard program is the same, 319 lines, sha256 4beebc1a… (c1_static_v3.txt).

### A3 The acceptance evidence, bullet by bullet

1. **Replicas, the actual entry point, tool shims, both volumes:** each run starts sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh in a replica rebuilt per run (the steps of a lifecycle sequence share one per version), lake and lean being logging shims, on a new 64 MB image (Case-sensitive APFS, CS; APFS, CI).
2. **The inherited control as the baseline record:** A1.
3. **Nested name, target, second alias, deeper parent, mixed-case suffix, sibling, cycles, lookups, simulated errors:** K18 below.
4. **The seven reuse items** (r7 cases rerun; base and v4 agree; E/guard/controls/compare_r7cand_r10.txt): the ordinary nested archive K17.N1 (archive); the marked target K17.N3 (marker); top-level aliases K17.R1–R5, E1–E5, U1–U5, A1, A2, X1, X2 (archive); frozen-M6-shaped archives K2 (8 cases), K6.link-outside-docs-to-archive, link-outside-docs-to-archive-subdir, docs-via-link-to-replica, docs-via-link-to-docs, relative-via-link-to-replica (marker); F2/F3 archives K1 (2), K3 (9), K6.link-to-F2F3-archive, link-to-F2F3-archive-no-marker; case-sensitive siblings K8.distinct-sibling-child (CS), K8.fresh-sibling-leaf (CS accepted, CI exists); unknown case mode K16.S9a, S9c, S9e, K17.S-probe-listing-fails-variant.
5. **Fresh paths; what is captured:** a new run folder per run. A refusal is met only with exit 2, empty standard output, an empty shim log, an unchanged fixture tree and the expected class and text; an acceptance with exit 97, empty streams, exactly the two shim calls, exactly the destination and its toolchain.txt created, that directory being the EVIDENCE lake saw.
6. **The commands actually run:** each launch appended its line to E/guard/controls/commands_run.txt; the harness wrote argv, interpreter and times to each run's invocation.txt. The r10 lines as recorded:

```
2026-12-02 19:01:12 UTC | python3 -I /private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/nsc/controls/nsc_guard_controls_b.py CS r10 --candidate /private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/nsc/guard/verify_plateau_slide_failure_candidate_v4.sh --label v4
2026-12-02 19:02:45 UTC | python3 -I /private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/nsc/controls/nsc_guard_controls_b.py CI r10 --candidate /private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/nsc/guard/verify_plateau_slide_failure_candidate_v4.sh --label v4
```

7. **The one production run:** A5.

**Counts of r10** (E/guard/controls/summary_r10.txt):

| Volume | Cases | Runs | ACTUAL runs | SIMULATED runs | TRACED runs |
|---|---|---|---|---|---|
| CS | 460 | 920 | 802 | 112 | 6 |
| CI | 458 | 916 | 798 | 112 | 6 |

Every expectation was met. Against r7's candidate one case changed outcome, on each volume: K17.N2, accepted → archive (compare_r7cand_r10.txt). Of the refusals both versions share, 11 texts per volume differ: 8 archive refusals made by the base's name rule and by v4's identities (K17.N1 among them), and the three K17.S-g3b-listing-fails cases; all 147 archive refusals of v4 name an identity (E/guard/controls/cross_mode_r10.txt).

**Group K18** (E/guard/controls/k18_compact_r10.txt; A = accepted, a class = refused; 79 cases on CS, 78 on CI):

| Route or property | Cases | Base → v4 | Volume | Kind |
|---|---|---|---|---|
| nested link; target; second alias; via an alias of docs/ | N2.1–6 | A → archive | both | ACTUAL |
| existing deeper parent | D1–4 | A → archive | both | ACTUAL |
| archive name inside an archive | I1, I2; I3 | A → archive; archive (unchanged) | both | ACTUAL |
| external sibling, fresh names | O1–4 | A → A | both | ACTUAL |
| nested link to a plain directory of docs/; link into docs/; nested link to the replica root | P1, P2; IN1, IN2; UP1, UP2 | P1, P2, UP1 A → archive; IN1, IN2 archive (unchanged); UP2 A → A | both | ACTUAL |
| dangling link; file named *_evidence | G1–3 | exists, parent (unchanged) | both | ACTUAL |
| mixed-case suffix, link and real | M1–4 | M1, M2 A → archive; M3 archive, M4 parent (CS) or archive (CI), unchanged | both | ACTUAL |
| four levels down, real and link | L1–4 | L1, L2 archive (unchanged); L3, L4 A → archive | both | ACTUAL |
| case-distinct twins | H1–3; H4, H5 | unchanged: archive, archive, A; exists, archive | CS; CI | ACTUAL |
| directory-link cycles; cyc_evidence to its parent | C1–6; Y1–5 | C3, C6, Y1–3 A → archive; the others A → A | both | ACTUAL |
| the walk's listings | W1–3 | A → A | both | TRACED |
| self-link ring_evidence (ELOOP); unlistable, unsearchable; link through a file or into an unsearchable directory | R1, R2; U1–5, T1 | A → lookup | both | ACTUAL |
| faults on a nested listing, lstat, stat | 14 | A → lookup; lstat ENOENT A → A | both | SIMULATED |
| the limit: a name reached only through a plain link; an archive link holding one | LIM1–3; Z1–3 | unchanged: A, marker, A; archive, A, A | both | ACTUAL |

The cycles terminate: every C1–C6 run ended within 0.041 s (limit 60 s per run). In W1–W3 the listings equal the physical directories under docs/, none twice: 23, 102 and 23.

### A4 The session's independent sample

The session's own harness ran 75 cases (E/guard/session_sample/): 54 inherited from the previous milestone's sample, 21 new for nested names.
- **The base**, on the scratch volume: 66 met; the nine not met are all new: U1–U3, U5, U9b, U10a, U11, U12 and U15.
- **v4**: 75 of 75 met on the scratch volume; 73 of 75 on a case-sensitive image, where the other two, S7b and S10e, are inherited cases whose own note gives the opposite, case-sensitive outcome.

### A5 The one production run

**Placement.** The subagent placed v4 by one Python command, after the session had accepted v4 (its own sample: A4): sha256 f593776f… before, 8fc29649… after; mode 644 and inode kept.

**The run.** Once, in the background, with nice -n 19, into a new ordinary scratch directory: 19:19:00 to 19:19:15 UTC, exit 0, 308 lines, the last verify_plateau_slide_failure: PASS (python3: the pyenv shim, Python 3.13.12; lake: /opt/homebrew/bin/lake). The recorded line:

```
production run: EVIDENCE=/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/nsc_run/focused_out nice -n 19 sh /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_slide_failure/verify_plateau_slide_failure.sh (launched Wed Dec  2 19:19:00 UTC 2026)
```

**The five files** (E/focused/) equal the Git blobs at c03ea00f under docs/m2_focused_archive_guard_component_k_anchor_e_evidence/focused/: by cmp and sha256 against the session's copies of the blobs (the subagent; E/process/subagent/steps_log.txt), and by cmp against git cat-file (the session, 19:22:39 GMT; E/focused_run/session_cmp_of_five_outputs.txt).

| File | Bytes | sha256 |
|---|---|---|
| plateau_slide_failure_kernel_axiom_audit.txt | 2636 | a2fa0f9a… |
| plateau_slide_failure_kernel_declarations.txt | 5859 | 0e9c2458… |
| plateau_slide_failure_kernel_identities.txt | 10143 | d117ca66… |
| plateau_slide_failure_theorem_statements.txt | 2406 | 4510d328… |
| toolchain.txt | 106 | 20f42f89… |

**Signatures and declarations.** Three public signature heads (statements file, lines 1, 22, 32): `Signatures captured for 3 public theorems; they equal the expected statements byte for byte.`[E:focused_run/focused_run_output.txt:307] The declarations file: a header, 18 rows, end 18: `Kernel dependency audit passed for 18 plateau slide-failure declarations: 3 public theorems, 3 private declarations, 12 generated auxiliaries.`[E:focused_run/focused_run_output.txt:304]

**The captured output** differs from the previous run's only in four blocks of Lake's replay log, 25 lines each way (E/focused_run/output_vs_record.diff): the 22-line StoppedShadow block comes at job 164 instead of 178, and three job counters shift; with the counters blanked, the two are the same multiset of lines (E/process/subagent/steps_log.txt).

### A6 Limits and open points

**Limits of the placed script** (E/guard/spec_check_v4.txt, amending L1 to L10 of the previous milestone's spec_check_v2.txt): L1, between the lookups and the mkdir only the exclusive mkdir protects; L2 (new), an archive name reachable only through a directory link is recognised only by its target's marker, unless that target is already protected; L3, outside docs/ an archive is recognised by its marker, or by identity when a name under docs/ leads to it; L4, an unmarked, unreserved archive not named *_evidence is not recognised; L5, a run directory without toolchain.txt is unprotected; L6, docs/ is the working directory's; L7, without python3 3.10+ every destination is refused; L8, destinations outside docs/ face only the leaf, parent, exists, marker and identity rules; L9, the here-document's temporary file; L10, before Python 3.13.4/3.12.11 strict realpath dissolves file/.. lexically.

**The reading question for the author.** The commission asks to recognise an archive name `at any depth under the repository’s docs/`[C:13] and to `Keep discovery bounded to identifying archives belonging to docs/`[C:13]. The session read this as bounding the walk to what physically lies under docs/; so an archive name reachable only through a directory link (docs/plain_link/x_evidence with plain_link leading out of docs/; an _evidence link inside an _evidence link's target) is recognised only by its marker: K18.LIM1 accepted, LIM2 marker, Z2 and Z3 accepted; the session's U6 and U7. Following link targets would take the walk outside docs/, as far as a link leads (a whole volume, for a link to a high directory). Is this the reading the author intends?

**Fail-closed.** Any failed listing under docs/, and any failed lstat or stat there other than ENOENT, refuses every destination until it is repaired. The session counted the real docs/ read-only, without names, before the production run: 569 directories, 10,487 entries, no symbolic link, 118 directories named *_evidence, no lookup error. Refusal texts can name deep entries of docs/, so a refused production run's output belongs in private.

**Who decided what.** The design H0 to H6 and the independent sample: the session; the implementation, the harness changes, the control runs r9 and r10 and the production run: the subagent.

## Part B — the correction note

Keyed to B3, B4, B5, B7, B8, B9 and B10 of docs/m2_focused_archive_guard_component_k_anchor_e_report.md at c03ea00f (Part B, lines 180–401). That report stays as it is: this note supersedes its sentences; it does not edit them.

**Setting.** (H), retained in full: `ordered odd blank returns u < v, BlankReturnDataEq u v, FirstSinglePass u v ρ and failure of the immediate +2 slide`[C:25].
- x is the selected witness: at ρ = 3 a contact cell; at ρ ≥ 4 the mask cell that terminal_alternatives places on a lap-(u + 3) companion.
- s is the role side, b a side off the arc of s, and K the T_u curve through ⟨x, b⟩.
- δ is `noncomputable def labelDifference (i j : Nat) : Labels :=`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:51] at (u, v).
- Status words: KT, EP (a deduction of the report at c03ea00f), NP, OPEN. A paper deduction is never called proved.
- Party of each NP: "both" (the subagent's note, E/paper/correction_note_v1.md, and the session's notes, E/paper/session_note_closed.md, independently), "subagent", or "session, checked by the subagent in Phase P2".

### (1) B5/B10 — common data

**Superseded.** `The traversal premises are shared between the histories once one record and one oracle serve both returns, which is`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:291] `not established (NP, subagent).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:292] and `Whether one record and one oracle serve both returns.`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:393]

**Corrected** (KT, at i = u, j = v). `theorem commonPackage_of_blankReturnDataEq : ∀ (i j : Nat), BlankReturnDataEq i j →`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:115] gives, from the base-return equalities alone, one record R and one oracle pair, each oracle on what the file's docstring calls the `original domain`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:24] (lines 24–25):
- the rotor oracle `(o : {c : Cell // ¬ R.Material c} → Rotor)`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:116], on the cells that are not material in R;
- the visitedness oracle `(ov : {u : Cell // ¬ R.erase.NDom u} → Bool)`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:117], on the cells outside the N-domain of the erased record R.erase;
- both correct at both returns: `RealisesArcs R blank i ∧ RotorOracleCorrect blank blank_blockAligned i R o ∧`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:118], and lines 119–121.

In `theorem E_recognised`[M2:TurmiteLean/Parity/DecisionAnchor.lean:287] this discharges `(hR : RealisesArcs R σ₀ i)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:287] and `(ho : RotorOracleCorrect σ₀ hb i R o)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:288] for i = u and i = v, with one R and one o. No premise mentions the visitedness oracle (NP, both).

Still needed:
- `(hv : ValidContext σ₀ i ctx)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:289];
- a half-edge e that is an entry, `(he : TruchetOrientation.isEntry e = true)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:290], at the cell, `(hcell : e.cell = ctx.cell)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:290], distinct from the normalised start, `(hne : e ≠ normalise R o ctx.start)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:291];
- connected to that start in the base tiling, `(hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start e)`[M2:TurmiteLean/Parity/DecisionAnchor.lean:291].

**Reason.** The bridge's converse supplies what B5 and B10 left open.

### (2) B4/B5 — the valid context at x

**Superseded.**
- `Its role arc carries δ = 0, so x supplies no E anchor (NP, both).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:264] and `connectivity fails at x (NP, session, checked).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:266]
- `The base data force no such cell, no valid context on K and no anchor encounter (NP, both).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:275]
- `is the domain together with a role side`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:283] `off whose arc the start lies (the other arc).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:284]

**Corrected.**

The context. ctx = ⟨kind, x, b⟩ (`structure DecisionContext where`[M2:TurmiteLean/Parity/DecisionAnchor.lean:148]). Its start is `⟨ctx.cell, ctx.other⟩`[M2:TurmiteLean/Parity/DecisionAnchor.lean:154] = ⟨x, b⟩, on K. `def ValidContext`[M2:TurmiteLean/Parity/DecisionAnchor.lean:174] asks `ctx.Domain σ₀ i ∧ ∃ r, ctx.RoleSide σ₀ i r ∧ ctx.OtherArc σ₀ i r`[M2:TurmiteLean/Parity/DecisionAnchor.lean:175].

**History u** (NP, both).
- ρ = 3, node 7.
  - Domain: `passCount σ₀ (i + 3) y = 1 ∧ ¬ GammaCells σ₀ (i + 2) y ∧ ¬ K2 σ₀ i y`[M2:TurmiteLean/Parity/DecisionDomains.lean:190]. The pass is SinglePass's `visitCount (lapIter (i + k) Parity.blank) x = 1`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:53] at k = 3; F3's forward branch proves the exclusions (SlideFailure.lean:73–77).
  - Role side: `| .node7 => OnGamma (lapIter (i + 3) σ₀) ⟨ctx.cell, r⟩`[M2:TurmiteLean/Parity/DecisionAnchor.lean:165], with r = s. s lies on the Γ_{u+3} arc: by `theorem node7_role_arc`[M2:TurmiteLean/Parity/DecisionDomains.lean:225], that arc lies on a lap-(u + 2) companion (`∃ x u, SiteAt σ₀ (i + 2) x u ∧`[M2:TurmiteLean/Parity/DecisionDomains.lean:227]; SiteAt is `AttachedAt (lapIter j σ₀) x u`[M2:TurmiteLean/Parity/DecisionDomains.lean:54], OnCompanion `∃ x u, AttachedAt σ x u ∧`[M2:TurmiteLean/Parity/Companions.lean:35] a connection), so it carries δ = 0, as does s. The two arcs of a mask cell carry different δ.
- ρ ≥ 4, node 11.
  - Domain: `def Node11Domain (i : Nat) (z : Cell) : Prop := PiDomain σ₀ (i + 2) z ∧ ¬ K2 σ₀ i z`[M2:TurmiteLean/Parity/DecisionDomains.lean:193], proved for the alternative's mask cell in F3's forward branch (SlideFailure.lean:78–89).
  - Role side: `| .node11 => AttachedArcs σ₀ (i + 3) ⟨ctx.cell, r⟩`[M2:TurmiteLean/Parity/DecisionAnchor.lean:166], where AttachedArcs is `OnCompanion (lapIter j σ₀) p`[M2:TurmiteLean/Parity/DecisionDomains.lean:58]. Here r = s.
- Off-arc relation, both kinds: `ctx.other ≠ r ∧ ctx.other ≠ (tiling (lapIter (i + 3) σ₀) ctx.cell).mate r`[M2:TurmiteLean/Parity/DecisionAnchor.lean:170], in T_{u+3}. The laps u to u + 2 leave x untouched (`theorem tile_unchanged_of_untouched`[M2:TurmiteLean/Parity/DecisionDomains.lean:245]), so its tile is the same in T_u, T_{u+2} and T_{u+3}.

**History v** (NP; session, checked by the subagent in Phase P2). Each clause transfers through the field relation, `∀ k, k ≤ τ → lapIter (j + k) Parity.blank = toggleOn (lapIter (i + k) Parity.blank) (returnMask i j)`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:72].
- Four stage-one facts are kept by every toggle: `tiling (toggleOn σ T) = tiling σ`[M2:TurmiteLean/Parity/ComponentToggle.lean:105], `OnGamma (toggleOn σ T) = OnGamma σ`[M2:TurmiteLean/Parity/ComponentToggle.lean:217], `GammaCell (toggleOn σ T) = GammaCell σ`[M2:TurmiteLean/Parity/ComponentToggle.lean:221] and `visitCount (toggleOn σ T) = visitCount σ`[M2:TurmiteLean/Parity/ComponentToggle.lean:229].
- Companions need `(hT : ∀ x, T x → visitCount σ x = 0)`[M2:TurmiteLean/Parity/ComponentToggle.lean:266] for `OnCompanion (toggleOn σ T) = OnCompanion σ`[M2:TurmiteLean/Parity/ComponentToggle.lean:267] and `CompanionCell (toggleOn σ T) = CompanionCell σ`[M2:TurmiteLean/Parity/ComponentToggle.lean:273]. That hypothesis is `∀ k, k < τ → ∀ x, returnMask i j x → visitCount (lapIter (i + k) Parity.blank) x = 0`[M2:TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean:99].
- So the pass count and the origin curves at offsets ≤ 3 agree. `def K2 (i : Nat) (x : Cell) : Prop := GammaCells σ₀ i x ∨ GammaCells σ₀ (i + 1) x ∨ PiDomain σ₀ i x`[M2:TurmiteLean/Parity/DecisionDomains.lean:68] agrees at v and u: its Π part through the companions at offset 1 < ρ.
- The node-11 domain and role side follow through the companions at offset 3 < ρ, and OtherArc through the tiling.
- The context is valid at v as well.

**The values.** F2, `theorem returnMask_arcs_before_firstSinglePass`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:135], at k = 2 (ρ = 3) or k = 3 (ρ ≥ 4), applies to every role side r, which satisfies `(hs : OnCompanion (lapIter (u + k) Parity.blank) ⟨x, s⟩)`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:138]. It gives `labelDifference u v ⟨x, s⟩ = 0 ∧`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:139] and, off the arc, `labelDifference u v ⟨x, b⟩ = 1)`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:143].

**Why recognition fails** even with the valid context and common oracles (NP, both):
1. hR, ho and hv hold.
2. E_recognised would then give `(tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨ctx.cell, r⟩`[M2:TurmiteLean/Parity/DecisionAnchor.lean:293].
3. But δ is admissible (`theorem labelDifference_admissible`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:59]), hence `(h : (tiling σ).CurveConnected p q) : δ p = δ q`[M2:TurmiteLean/Parity/AdmissibleChange.lean:147] on T_u = T_v. So ⟨x, b⟩ (δ = 1) is not connected to ⟨x, r⟩ (δ = 0).
4. Which premise fails, and for which entry: by `theorem entry_other_arc`[M2:TurmiteLean/Parity/DecisionAnchor.lean:255] with `theorem normalise_eq_arcEntry`[M2:TurmiteLean/Parity/DecisionAnchor.lean:273], an entry e at x other than the normalised start is the entry of the role side's arc; by `theorem arcEntry_connected`[M2:TurmiteLean/Parity/DecisionAnchor.lean:260] it is curve-connected to ⟨x, r⟩, so it carries δ = 0, and hconn, its connection to the start (δ = 1), fails. So he, hcell, hne and hconn cannot hold together for any e; hR, ho and hv do hold.

Validity does not fail, so B4's `no valid context on K`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:275] is withdrawn. Claims about other decision cells stay within B4 (`An arbitrary decision cell z on K.`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:267]) and B7's case verdict.

**Reason.** B4 and B5 asserted the failure without the context or the tiling of the off-arc relation. B4 also denied the valid context that (H) supplies.

### (3) B9/B10 — reflection and CL3

**Superseded.**
- `The reflection symmetry of δ.`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:395]
- Under `(prose only; no Lean written):`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:377], the item `CL3: δ q = 1 ⟹ ¬ MeetsLine q (subagent).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:382]
- The paper status of line avoidance, `So K, and every curve of supp δ, misses the line (NP, subagent; the`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:258] and `anchor of the library decides K at u or at v (NP, both; D: subagent).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:348]

**Corrected** (NP, both).
- labelDifference is `labels, written exactly as in`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:50] blank_returns_classification, and `exact (blank_returns_classification i j hi hj hV hrot hrec).1`[M2:TurmiteLean/Highways/PlateauSeparation/Shadow.lean:62] type-checks against it.
- `theorem blank_returns_classification (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1)`[M2:TurmiteLean/Parity/ReflectionReturns.lean:162] takes (H)'s oddness and the three conjuncts of `def BlankReturnDataEq (i j : Nat) : Prop :=`[M2:TurmiteLean/Parity/ReturnDataBridge.lean:57] in the same orientation. At (u, v) it gives (KT):
  - `(∀ q, historyParity blank blank_blockAligned i (reflectHalfEdge q) +`[M2:TurmiteLean/Parity/ReflectionReturns.lean:171] … (lines 172–173): δ(reflectHalfEdge q) = δ(q);
  - `(∀ q, MeetsLine (tiling (lapIter i blank)) q →`[M2:TurmiteLean/Parity/ReflectionReturns.lean:174] δ(q) = 0, in the base tiling T_u.
- MeetsLine is a property of the curve: `∃ q, T.CurveConnected p q ∧ OnMirrorLine q`[M2:TurmiteLean/Parity/AxisIncidence.lean:49], independent of the representative (`MeetsLine T p ↔ MeetsLine T p'`[M2:TurmiteLean/Parity/AxisIncidence.lean:53]).
- So CL3 (δ(q) = 1 implies that the curve through q misses the mirror line) is the contrapositive of the second conjunct: an immediate corollary, not a new proof obligation.
- Reflection symmetry is not open, and every curve of supp δ misses the mirror line.

**Reason.** Both are conjuncts of a KT theorem whose hypotheses (H) supplies exactly.

### (4) B3/B7 — the witness at ρ = 4

**Superseded.** `a witness need not be a contact cell, since the node-11 domain asks no pass at`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:246]

**Corrected** (NP, both).
- **Established.** At ρ = 4 every contact cell is a node-11 mask witness.
  - SinglePass puts it in M (`returnMask i j x ∧ visitCount (lapIter (i + k) Parity.blank) x = 1`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:53]).
  - `theorem contact_cell_on_companion`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:88] at τ = 4 gives `CompanionCell (lapIter (i + (τ - 1)) Parity.blank) x ∧`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:91] and the two exclusions. Together these are `AttachedCells σ₀ (i + 1) x ∧ ¬ GammaCells σ₀ i x ∧ ¬ GammaCells σ₀ (i + 1) x`[M2:TurmiteLean/Parity/DecisionDomains.lean:65] at i = u + 2.
  - ¬ K2 holds by `theorem original_mask_avoids_K2 (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j) :`[M2:TurmiteLean/Highways/PlateauTerminalSliding/ShiftedData.lean:256], `∀ x, returnMask i j x → ¬ K2 Parity.blank i x`[M2:TurmiteLean/Highways/PlateauTerminalSliding/ShiftedData.lean:257].
- **Unproved** (OPEN): the converse.
- **The definition settles nothing.** Node11Domain (above) is silent on the lap at u + 4. That leaves the converse undecided but supplies no reachable non-contact witness: nothing derived from (H) yields a cell of M in Node11Domain u that the lap at u + 4 does not pass once.
- **The F3 witness is existential** (`∃ x : Cell, returnMask u v x ∧`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:67]). The selected x is a witness only through the premises (SlideFailure.lean:73–77, 78–89), not by identification with F3's x. B3's `The selected x is a witness by choice; it is not identified with the`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:244] existential one stands.

**Reason.** B3 drew from a definition's silence a possibility no premise supplies.

### (5) B8 — the history swap

**Superseded.** `By the u ↔ v symmetry, deriving a one-history value of h on K would give (E_K).`[M2:docs/m2_focused_archive_guard_component_k_anchor_e_report.md:370]

**Corrected.** A swap yields (E_K) only if the same derivation, run in the orientation (v, u), applies to the same x, s, b and K, with every premise holding in both histories, and forces the same value (NP, both).

**Where u < v is used.** Only upstream of (H), to produce ρ and the terminal pair:
- `(hij : i < j)`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:139] of firstSinglePass_exists;
- `(hij : i < j)`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:187] of terminal_sliding;
- `(huv : u < v)`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:109], an ordered form that a derivation from (H) does not need.

No statement applied from (H) takes the order:
- F2: `No order between`[M2:TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean:24];
- F3: `with no comparison between`[M2:TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean:19];
- terminal_alternatives: `uses no order between`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean:40];
- the witness and shifted-data modules: `No statement here uses an order between`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:41];
- firstSinglePass_three_le: `No order between`[M2:TurmiteLean/Highways/PlateauFirstContact/Contact.lean:167];
- the toggle and bridge theorems above.

(Session, checked by the subagent in Phase P2.)

**The same x, s, b and K are available** (NP, subagent, Phase P2):
- returnMask v u = returnMask u v, since δ is symmetric.
- Equal visit counts at offsets ≤ ρ give FirstSinglePass v u ρ, with x among its witnesses.
- Γ_{v+3}, the companions at offsets below ρ and the tiles agree, so s, b and K are the same.

So what must be shown is that every premise holds in both histories. At ρ = 3 one does not:
- `theorem node7_exchange_history`[M2:TurmiteLean/Parity/DecisionDomains.lean:296] gives `ExchangeSet σ₀ (i + 3) y ↔ historyParity σ₀ hb i ⟨y, b⟩ = 1`[M2:TurmiteLean/Parity/DecisionDomains.lean:299];
- exactly one lap exchanges x, by `(Exchanged (lapIter (i + τ) Parity.blank) x ↔ ¬ Exchanged (lapIter (j + τ) Parity.blank) x)`[M2:TurmiteLean/Highways/PlateauTerminalSliding/Witnesses.lean:149].

The label 1 in the exchanging history alone gives no value 1 in the other, which carries 0 on K.

**Reason.** B8 took the symmetry of the hypothesis list for a symmetry of the derivation.

### Sentences of Part B superseded

| Section | Line | First words | By | Kind |
|---|---|---|---|---|
| B2 (not keyed) | 222 | b is a side off the arc of s | (2) | INCOMPLETE: tiling unstated |
| B3 | 246 | a witness need not be a contact cell | (4) | TOO STRONG |
| B4 | 257–259 | D. By blank_axis_zero | (3) | INCOMPLETE: a KT conjunct given as NP |
| B4 | 264–266 | x. Its role arc carries δ = 0 | (2) | INCOMPLETE |
| B4 | 275 | What the data force | (2) | WRONG: a valid context on K exists |
| B5 | 283–285 | The context. ValidContext is the domain | (2) | INCOMPLETE: OtherArc in T_{i+3} |
| B5 | 291–292 | The traversal premises are shared | (1) | WRONG |
| B7 | 347–348 | Under (H), for every decision cell | (3) | INCOMPLETE: D's status |
| B8 | 370 | By the u ↔ v symmetry | (5) | WRONG |
| B9 | 382 | CL3: δ q = 1 | (3) | WRONG: not a candidate lemma |
| B10 | 393 | Whether one record and one oracle | (1) | WRONG |
| B10 | 395 | The reflection symmetry of δ | (3) | WRONG |

Twelve sentences: 6 WRONG, 1 TOO STRONG, 5 INCOMPLETE (party: subagent; the B4 line 275 entry checked by the session).

### Not established, and unsure

- Parity.blank and blank are taken as one field, as B10 of the report reads them. δ's identification is kernel-checked by Shadow.lean:62 for the first conjunct only; the conjuncts used in (3) share its unfolding.
- No chain here was checked by Lean.

### The corrected verdict

`The missing implication is (H) ⇒ h_u⟨x,b⟩ = h_v⟨x,b⟩, which would contradict δ⟨x,b⟩ = 1.`[C:33] It is OPEN for ρ = 3, ρ = 4 and ρ ≥ 5. `No terminal pair is excluded.`[C:33]

Conditional paper results, retained (EP, each conditional on (H)):
- K persists as a curve through offset ρ (B6, lines 302–311).
- Node-7 E cannot decide K (B6, lines 295–297).
- Node-11 E on K at ρ = 3 can occur in at most the label-1 history (B6, lines 315–323; B7).
- For ρ ≥ 4 neither base return has a library anchor on K (B7, lines 344–354; D now by (3)).
- Each curve in the support of δ is anchor-free at its own label-0 return, and for ρ ≥ 4 at both base returns (B7, lines 355–357).

Left for the later review decision: whether reachability forces an anchor on a support curve at either return.

Open: anchor completeness; the even ρ ≥ 6 contact-witness question; the converse in (4).

## Part C — provenance

**Starting point and preservation** (the session's figures, from its own read-only commands; outputs in E/process/session/).
- Displayed at 18:25:32 GMT on 2026-12-02: HEAD c03ea00f83c2d42f44735a39f07b6981ace8e0c4 on lean/m2-focused-archive-guard-component-k-anchor-e-2026-12-01, sole parent b6363a65edbba1b33ecfabc65a33be55ebb675a9; toolchain leanprover/lean4:v4.34.1. The session created this milestone's branch at c03ea00f at 18:25:59 GMT (reflog). At 20:34:03 GMT it displayed the commit with its sole parent again (git rev-list --parents) and that reflog entry; HEAD was then on this milestone's branch (its state check of 20:33:44 GMT).
- At the start: nothing staged; no tracked file modified; 17 status entries, all untracked entries of the author; 8,802 tracked paths, of them 8,107 files in 110 archive directories under docs/; the author's untracked files: 1,514, list sha256 e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c, equal to the preceding milestone's (`Keep names and the list private.`[C:7]).
- State checks at the subagent's launch, after Phase 1, Phase 2, P1 and P2 (20:24 GMT), before P3 (20:33:44 GMT) and after P3 (22:05:44 GMT). The last five: HEAD c03ea00f on the new branch; nothing staged; 19 status entries, the 17, the commission's untracked record and the driver, changed as in A2; the other 8,801 tracked files, the 8,107 archive files (no status entry under their 110 directories) and the 1,514 untracked files (digest equal) unchanged; toolchain file, lake manifest and lakefile unchanged; 4 tags; no stash entry; no remote ref contains HEAD.
- After this text is frozen follow, in this order: the session's placement by script; its comparison of the placed tree with the parent by path, mode and blob, its archive check and its recomputation of the untracked count and digest; the subagent's check of the placed tree; the commit. The session records the placement and those checks in the commit message, whose paragraph on them it completes after them (so the evidence folder holds no copy of the message), and the comparison of the finished commit with its parent in its hand-back.

**Who did what.** The session: the commission's record, the briefs, the design H0 to H6, its own sample (A4), the frozen source notes, the acceptance decisions, the placement plan, the evidence README and the commit message. The subagent: the candidates, the harness changes, the control runs on disposable images (r9, a K18 smoke run with v3, 72 cases met; r10, the runs of record), the placement of v4, the one production run (A5), the correction note, the reading of the session's notes, the controls README, this text in three versions and its two readings of the session's two texts. Not rerun: the production run, and the earlier evidence: `The prior full-verifier and independent kernel records are sufficient for this driver-only change.`[C:21]

**Not placed:** the per-case logs of the smoke run r9 (its console, summary and invocation are placed), the images, mount points and replicas, and the subagent's private folder. Everything in the out/ folders of the two r10 runs is placed.

**The harness refusal.**
- In Phase P1 the harness's classifier refused one Bash command of the subagent before it ran: a grep for the declaration lines of four named Lean files under TurmiteLean/Highways, and a count of two names over a wildcard of that folder. The display began `Permission for this action was denied by the Claude Code auto mode classifier. Reason: [Unauthorized Access].`[E:process/subagent/conduct.txt:55].
- The subagent logged it (R1, 19:27:10 UTC) and handed back STOPPED. The session's decision, written 19:28:59 GMT, records that the subagent stopped at once, retried nothing and did not ask the session to run the command; the session's audit dates the command 19:26:46 UTC.
- The session dropped the search in every form, for both parties: its first question was answered by the verified citations of the report being corrected, its second was not needed. The subagent then read the Lean files it needed by name.
- The session states that it does not know why the classifier refused the command; the subagent does not know either. The session reported the refusal and its decision to the author.

**Failures, breaches and harness displays — the subagent's**, each with the clock reading of its log entry (UTC; E/process/subagent/), as logged when this text was frozen:
- Failures (failures.txt): F1, 18:33:14, a grep pattern; F2, 19:06:02, an inline script; F3, 19:40:53, and F4, 19:42:17, the note over its word limit, and one checker bug. Phase P2: F5, 20:02:51, a display command stopped by a grep that matched nothing; F6, 20:11:49, the first check of this text (Part A over its limit; two quoted command lines compared with their trailing space); F7, 20:20:23, and F8, 20:21:00, the controls README over its 450-word limit. Phase P3: F9, 20:54:42, a check script whose own table had two wrong line numbers, found by its own check; F10, 21:24:13, a Read of a guessed path; F11, 21:25:52, and F12, 21:26:15, a check script run twice under an older Python, writing nothing; F13, 21:57:19, an inline script; F14, 22:01:49, the end-of-phase status command, stopped by a zero count after writing its file. Phase P4: F15, 22:22:25, a grep pattern too complex for the shell's grep.
- Breaches (conduct.txt): B1, 18:33:58, git hash-object, and a rev:path with a relative repository path; B3, 19:09:14, two Edit calls in one message; B4b, 19:11:09, a repository-relative path as a grep pattern, in two commands; B5, logged 19:16:52, four Read calls in one message, found by the session's audit, which dates it 18:34:25; B7, 19:24:29, repository-relative path strings as awk patterns; B8, 20:22:06 (Phase P2), and B11, 21:58:21 (Phase P3), two Edit calls in one message; B9, 21:24:13, and B10, 21:48:40, each two Read calls in one message after a compaction.
- Logged as possible breaches and ruled no breach by the session: B2 (18:39:23), B4a (19:11:09) and B6 (19:19:50), the shell's grep and find functions.
- Harness displays (conduct.txt): D1 (before the first tool call; no clock reading), D2 (18:39:23), D3 (19:10:46), D4 (19:19:40), D5 (20:21:52), D6 (20:41:41), D7 (21:01:29), D8 (21:22:49), D9 (21:24:13), D10 (21:48:16), D11 (22:20:55) and D12 (22:26:50); and the refusal R1.
- The subagent's context was compacted six times: in Phase P2 (19:58:36), after the P2 hand-back (20:41:41), three times in Phase P3 (21:01:29, 21:22:49 and 21:48:16) and in Phase P4 (22:26:50).

**Failures — the session's**, items 0 to 10 of its failure list, with the time each was written (GMT):
- 0, 19:23:23: its first record of the five-file comparison counted 0 signature heads with a pattern typed without looking at the file; recorded again (3), the first record kept under a name that says so;
- 1, 20:33:29: a fallback for the node-7 role side in its frozen notes is wrong as stated (N-1); the branch is empty, so no correction changes;
- 2, 20:33:29 (at the start): its first header for the commission's record overstated what it had read of the previous report; recomposed before placement;
- 3, 20:33:29 (in P1): an adaptation script stopped on its own assertion, having written nothing; redone;
- 4, 20:33:29: its README's first version gave v3's difference as two comment lines (two passages, eight lines), its commit message's first version its sample without figures; both corrected;
- 5, 20:37:42 and 20:38:07: two misquotations in its briefs (the previous commission's sentence as this one's, replaced before sending; an added article);
- 6, 22:11:58: its starting-point figures put the 20:34 GMT display on the previous milestone's branch, followed by the second version; corrected;
- 7, 22:11:58: the subagent found five wrong or unsupported statements, twelve wording findings and a coverage gap in its second README and message; corrected;
- 8, 22:11:58: it handed over the P2 audit's protected-location match unexamined; corrected;
- 9, 22:11:58: its review of the first version missed A1's ambiguous name for the base; corrected;
- 10, 22:23:31: its own command count missed both starts of its sample (18:34:39, 19:14:40) and took a tag listing (18:25:32) for a repository write; handed over unremarked; corrected.

The session's audits of the subagent's record: Phase 1, 75 tool calls; Phase 2, 17; P1, 16 in the stopped part, with one error-flagged result (the refusal), and 20 in the resumed part; P2, 108 (36 Bash, 36 Edit, 26 Read, 9 Write, the hand-back), with one message of two tool calls (B8) and one error-flagged result (20:02:42, F5); P3, 205 (73 Bash, 61 Edit, 62 Read, 8 Write, the hand-back), with three messages of two tool calls (B9, B10, B11), two error-flagged results (21:23:02, F10; 22:01:35, F14) and one read-only git status (22:01:35); 441 in all. For P1 the audit found one tool call in every message, and in the resumed part no relative repository path and no command that redoes the dropped search. The session looked at every P3 pattern match and at P2's protected-location one: lean or lake (20:58:31, 21:31:07), two greps whose search pattern holds the word; python without -I (22:00:33, 22:00:46), two log texts naming python3 on PATH (the interpreter called with -I); a protected location (20:16:59, 20:41:41, 20:52:25; the pattern also counts .jsonl and .claude), two reads of the first lines of the control run's own results.jsonl in the subagent's scratch folder and one log line mentioning a path as text, none naming a protected location as a path to open. It found no breach beyond B9 to B11. By the session's script, the whole record up to the P3 hand-back holds 177 Bash commands: the two greps are its only lean or lake command-word matches, one starts the focused driver (19:19:00, the production run), none the full verifier. The subagent's Phase 1 hand-back counted one message with more than one tool call where the record has two. Phase P4 and the commit phase are audited after this text is frozen; those figures are in the session's hand-back.

**What is not claimed:** no Lean theorem is added or changed; Part B is not kernel-checked; whether a collision exists stays open; the ρ ≥ 4 reachability audit is not started.
