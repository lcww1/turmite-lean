# Commission — shifted records and finite terminal sliding, in Lean (recorded verbatim)

Issued 2026-11-27 22:46:59 GMT (the session record's stamp on the author's message: 22:46:59.780Z). The author's message consists of pasted text only: the session record holds it as one text block in which the harness's pasted-content tags enclose 71 lines, with nothing but white space outside the tags (2 characters before the opening tag, 1 after the closing tag). The orchestrating session (Claude Fable 5.2) extracted those 71 lines from its own session record by script at 22:48:15 GMT: 71 lines, 9,046 bytes, sha256 `a9981857a6a6728e593a71f99b2a5242aa72fcc49b44c5c6f54f0a89de524a09`. They are reproduced below the rule from that extraction by script; the session did not retype them. Line 3 of the text reads "Draft for issue by the author. Begin work when the author gives this commission to Claude Code."; the session takes the author's pasting of the text into this chat as that act. The session did not establish who drafted the text. Everything above the rule is the session's own header; everything below it is the pasted text.

Recorded 2026-11-27 22:49:30 GMT (the time this header was composed; the file was placed in the repository by the session's next command) by the orchestrating session, before substantive work: before any Lean source, report or evidence file of the repository was opened for this commission, and before the brief for the subagent was written. What preceded this record, by the session's own account. Before the commission: this same chat orchestrated the previous milestone (commit `c2d8f0d7cb95b2e4f13a6a9f6d840421939e3492`) and handed it back; the harness compacted the chat's context in between, so for that round the session works from the harness's summary, its own notes and the files on disk. After the commission: at 22:47:33 GMT it displayed HEAD `c2d8f0d7cb95b2e4f13a6a9f6d840421939e3492` on `lean/m2-plateau-first-single-pass-2026-11-27`, its parent `6abe849ab7f31281c243b54ba07cc4b7cec383d1`, the toolchain file (`leanprover/lean4:v4.34.1`) and the unfiltered working tree (17 untracked entries, all the author's: `backups/` and sixteen `docs/postrelease_*` entries; nothing staged, no tracked file changed), which is the commission's baseline: no discrepancy; in the same command it listed the names of the previous round's scratch tools; it then displayed seven tools (the clock, baseline and check scripts, two scripts for a commission's record, the header template of the previous record, and the extraction script of an earlier round from its notes' archive) and made adapted scratch copies of three of them for this round; between 22:48:23 and 22:48:32 GMT it hashed the 6,637 tracked files, the 5,971 tracked files in the 103 directories under `docs`, and the author's 1,514 untracked files (the same list as before the previous milestone), counted 94 local branches, 4 tags and no stash entry, and found no name in `docs` with this commission's stem and neither `TurmiteLean/Highways/PlateauTerminalSliding` nor `scripts/plateau_terminal_sliding`; at 22:48:36 GMT (the reflog's time) it created the branch `lean/m2-plateau-terminal-sliding-2026-11-27` from that baseline, alone in its command; it then displayed `AGENTS.md` in full (99 lines) and two of its self-audit scripts. By a script reading of the session record at 22:48:56 GMT, 12 tool calls of the session were recorded since the commission's stamp, and none of their results recorded up to then carried the harness's error flag. The session's working directory is a worktree that the desktop app made under `~/Claude/Turmites/.claude/worktrees/`; the session has written nothing in it and nothing elsewhere in the Turmites or vant-hunts trees.

---
Claude Code commission — Shifted records and finite terminal sliding

Draft for issue by the author. Begin work when the author gives this commission to Claude Code.

1. Baseline and mathematical question

Work on the M2 in /Users/liamwelsh/Claude/turmite-lean. Read AGENTS.md. Expected HEAD is c2d8f0d7cb95b2e4f13a6a9f6d840421939e3492 on lean/m2-plateau-first-single-pass-2026-11-27, parent 6abe849ab7f31281c243b54ba07cc4b7cec383d1, Lean 4.34.1. Check HEAD, branch, index and unfiltered status before writing. The baseline has a clean tracked tree and 17 author-owned untracked entries. Preserve pre-existing work. Report a baseline discrepancy before changing the checkout. Use a fresh local branch and record the issued commission verbatim.

Formalise §5 of docs/m2_plateau_first_contact_report.md from “The shifted pairs” through “Terminal normal form”. The objects and timestamps are fixed by the Lean sources. Start from TurmiteLean/Highways/PlateauFirstContact/{Contact,StoppedShadow,Bounds}.lean and PlateauSeparation/Shadow.lean. Use Parity/ReturnDataBridge.lean, StageRecord.lean, ChangeClassification.lean, ComponentToggle.lean, Companions.lean and DecisionDomains.lean for the relevant definitions and bridges. The paper gives the targets. The c2d8f0d7 theorems supply the stopped shadow, the actual-label identity, the rotor break and the contact bounds.

Take odd natural indices i < j on the actual blank trajectory with BlankReturnDataEq i j. Write σ_r, V_r for the existing blank stage field and visited set, R_r = stageRecord σ_r V_r, δ = labelDifference i j and M = returnMask i j. Obtain τ from firstSinglePass_exists. Write Sτ(x) for SinglePass i j τ x. Individual lemmas may take FirstSinglePass i j τ as a premise. The final reduction must derive its witnesses from the original collision hypotheses alone.

2. Classify complete shifted data before the break

For every natural k with k + 2 ≤ τ, prove both directions of

    BlankReturnDataEq (i+k) (j+k)
      ↔ ∀ x, M x → ¬ CompanionCell σ_(i+k+1) x.

Here CompanionCell includes every cell on a companion attached by the indicated lap. This criterion includes odd k, when the shifted returns are even. Use the generic stored-record lemmas. On this range the visited sets and rotor fields already agree, so the same criterion classifies R_(i+k) = R_(j+k). Give the equivalent formulation that M avoids K2 Parity.blank (i+k), using K2_iff and the zero counts on M at k and k+1.

For sufficiency, supply both zero-count premises and the companion premise of stageRecord_toggleOn. For necessity, a mask cell on the indicated companion is off both relevant origin curves, hence lies in the stored parity domain. Use parity_eq_on_piDom, or the underlying record projections, and parity_toggleOn. Respect the two visited-set arguments and the dependent domains of the stored π fields.

3. Identify the four guaranteed differences

Use the same τ and any x with Sτ(x). Such a cell exists. Prove the witness at each offset and deduce ¬ BlankReturnDataEq (i+k) (j+k) for every τ−2 ≤ k ≤ τ+1. Use 3 ≤ τ when rewriting natural subtractions.

    k = τ−2   Stored π differs at x. Use gammaCell_lap_confined at offset τ−1 and the zero counts below τ to put x on a companion of that lap and off the two record origin curves. Exhibit membership in each record’s π domain and compare its values at x.
    k = τ−1   The stored F1 decisions at x differ. These are the exchange decisions for the laps at i+τ and j+τ.
    k = τ     The stored F0 decisions at x differ. The same laps are now the current laps. Both singly pass x, and exchanged_single_iff with the opposite symbol parities gives opposite decisions.
    k = τ+1   The rotor fields differ at x by rotor_break. This suffices for inequality of the permitted data at this offset.

At τ−2 the criterion in §2 still holds and its avoidance condition fails. Earlier offsets can also fail that condition. At the original pair M avoids K2 Parity.blank i. Keep the four shifted witnesses at their own timestamps.

4. Prove the exact two-step slide

With the original collision hypotheses and its least τ, prove

    BlankReturnDataEq (i+2) (j+2)
      ↔ 4 ≤ τ ∧ (∀ x, M x → ¬ CompanionCell σ_(i+3) x).

Handle τ = 3 by the F1 witness at k = 2. For τ ≥ 4 use §2 at k = 2. At τ = 4 this is the overlapping τ−2 endpoint, so a successful slide in fact requires τ ≥ 5.

For a successful slide prove that i+2 and j+2 form an ordered odd collision, their actual label difference is δ, their return mask is M, and FirstSinglePass (i+2) (j+2) (τ−2) holds. Use labelDifference_shift and the definition of returnMask. Transport the contact witness and its minimality by reindexing SinglePass. These facts justify reapplying the criterion to the new pair.

5. Reduce every collision to a terminal collision in finitely many slides

Prove a single existence theorem for the full chain. For some n ≤ (τ−3)/2 (natural division), put i_r = i+2r and j_r = j+2r. For every r ≤ n require an ordered odd collision at (i_r,j_r), with original δ and M and least offset τ_r satisfying τ_r + 2r = τ. For each r < n the proved one-step criterion licenses the next pair. At r = n require both the collision itself and

    ¬ BlankReturnDataEq (i_n+2) (j_n+2).

Induction on the decreasing least offset suffices. Permit n = 0. For τ* = τ_n and i* = i_n, prove the following terminal alternatives using the original mask.

    τ* = 3  and  ∃ x, M x ∧ CompanionCell σ_(i*+2) x,  or
    4 ≤ τ*  and  ∃ x, M x ∧ CompanionCell σ_(i*+3) x.

In the first case take a singly passed contact cell and use confinement one lap earlier. In the second case use the failed slide criterion. The stopping condition concerns the immediate +2 successor. It supplies no classification of arbitrarily later pairs. This reduction is conditional and is compatible with determination on R remaining open.

6. Component persistence and scope

Use component persistence only where a proof needs it. The shifted-record criterion and mask transport have direct proofs from the existing stage and label laws. If a component argument is necessary, for a half-edge p with δ p = 1 and k ≤ τ state precisely which membership equivalence you need. Persistence of the whole component would mean (tiling σ_i).CurveConnected p q ↔ (tiling σ_(i+k)).CurveConnected p q for every half-edge q. Justify the needed equivalence from untouched support cells during laps at offsets < τ and the actual label identities. Do not assume persistence at τ+1, persistence of unrelated components, or admissibility of δ at shifted stages from mask equality alone. If the main proofs avoid persistence, say so in the report. Reflection, a general component classification and a reachability proof are outside this commission.

7. Preservation and acceptance

Use new Lean modules in a sibling directory and namespace such as TurmiteLean/Highways/PlateauTerminalSliding/. Keep earlier statement generators and declaration inventories separate. Preserve all existing Lean sources and statements, every frozen M6 file including plans, validators, outputs, transcripts and hashes, all prior evidence and reports, the toolchain, dependencies and author-owned untracked material. Use a fresh report and evidence destination. A separate verification driver or an additive stage in scripts/verify_parity.sh may check the new modules.

Compile the new modules explicitly with the pinned toolchain. Run the repository verifier into a fresh destination. Compare its eleven inherited outputs byte for byte with docs/m2_plateau_first_single_pass_evidence/. Record elaborated target statements and the kernel audit of every new constant by defining module, including private and generated auxiliaries. Check all new safe declarations and their dependency closure with the pinned exporter and nanoda from an isolated final-source snapshot. Reconcile the export roots with the audit, bind results to source and export hashes, and use the established axiom policy and positive and negative controls. Use conservative serial M2 resources. Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts.

Use symbolic proofs at variable return indices. No new concrete-stage evaluation, including scratch probes, simulation, Golly, replay experiments or empirical runs. No Addendum 4, M5 or remote work. Leave the Turmites and vant-hunts reference trees untouched.

Hand back a concise mapping from each target to its declaration, with exact hypotheses, witness fields, offset ranges and terminal bound. Identify any missing implication or weaker result explicitly. Distinguish checks actually run from earlier evidence and credit proof authors, reviewers and tool-generated outputs accurately. Verify the final diff and preservation against the starting baseline. On completion, make one local commit by explicit paths. End at hand-back, with no push, tag, amend or default-branch change.
