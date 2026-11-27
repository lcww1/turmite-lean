# Commission — first single-pass contact on a blank-return plateau, in Lean (recorded verbatim)

Issued 2026-11-27 14:39:16 GMT (the session record's stamp on the author's message: 14:39:16.330Z). The author's message consists of typed words only, with no pasted text; it reads, in full: `Here is the commission: read /Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/deliverables/m2-plateau-first-single-pass-commission-20261127.txt` (173 characters). The orchestrating session (Claude Fable 5.2) read the named file with its file-reading tool (call stamped 14:39:22.806Z; 75 lines displayed) and at 14:40:14 GMT copied it with `cp -p`: 75 lines, 9,074 bytes, sha256 `507eaacb8f0d82bd80a408cf9c4ca068fdfb239727dc6f87c137e0f12bffdfe2`, the same for the file and for the copy. The file system gives the file's creation as 14:35:03 GMT and its last modification as 14:35:23 GMT, before both. The 75 lines are reproduced below the rule from that copy by script; the session did not retype them. Line 3 of the file reads "Draft for issue by the author. The execution instructions below take effect when the author gives this commission to Claude Code."; the session takes the author's message quoted above as that act. The session did not establish who drafted the file's text. Everything above the rule is the session's own header; everything below it is the file.

Recorded 2026-11-27 14:43:26 GMT (the time this header was composed; the file was placed in the repository by the session's next command) by the orchestrating session, before substantive work: before any Lean source, report or evidence file of the repository was opened in this round, and before the brief for the subagent was written. What preceded this record, by the session's own account. Before the commission (this chat began at 14:34:50 GMT): the session read the handover note and one section of the topic notes that an earlier session wrote, and at 14:35:18 GMT displayed HEAD and the unfiltered working tree. After the commission: at 14:40:14 GMT it displayed HEAD `6abe849ab7f31281c243b54ba07cc4b7cec383d1` on `docs/m2-plateau-first-contact-audit-2026-11-27`, its parent `52d93f1125c85f27e32f61ad458ce6b32f2f0d89`, the toolchain file (`leanprover/lean4:v4.34.1`) and the unfiltered working tree (17 untracked entries, all the author's: `backups/` and sixteen `docs/postrelease_*` entries; nothing staged, no tracked file changed; 6,391 tracked files, 93 local branches, 4 tags), which is the commission's starting point; it displayed `AGENTS.md` in full (99 lines); it listed the names in its notes' archive of earlier rounds' scratch tools, displayed seven of them (the clock, baseline and check scripts, the commission extraction script, the header template of the previous record, two self-audit scripts) and re-read its notes on the previous Lean milestone; between 14:41:36 and 14:41:44 GMT it hashed the 6,391 tracked files, the 5,734 tracked files in the 102 directories under `docs`, and the author's 1,514 untracked files (the same list as before the previous milestone); at 14:41:49 GMT (the reflog's time) it created the branch `lean/m2-plateau-first-single-pass-2026-11-27` from that baseline, alone in its command; it then found no name in `docs` with this commission's stem and neither `TurmiteLean/Highways/PlateauFirstContact` nor `scripts/plateau_first_contact`. By a script reading of the session record at 14:42:28 GMT, the session had made 25 tool calls, and none of their results recorded up to then carried the harness's error flag. This session is a new chat: it works from a handover note and topic notes written by the earlier session that orchestrated the previous milestones (commits `52d93f1125c85f27e32f61ad458ce6b32f2f0d89` and `6abe849ab7f31281c243b54ba07cc4b7cec383d1` among them) and has no other record of that work. Its working directory is a worktree that the desktop app made under `~/Claude/Turmites/.claude/worktrees/`; up to this record the session has written nothing in it and nothing elsewhere in the Turmites or vant-hunts trees.

---
Claude Code commission — Formalise first single-pass contact on a blank-return plateau

Draft for issue by the author. The execution instructions below take effect when the author gives this commission to Claude Code.

1. Starting point and scope

Work on the M2 in /Users/liamwelsh/Claude/turmite-lean. Read its AGENTS.md. Verify the branch docs/m2-plateau-first-contact-audit-2026-11-27, HEAD 6abe849ab7f31281c243b54ba07cc4b7cec383d1, parent 52d93f1125c85f27e32f61ad458ce6b32f2f0d89 and Lean pin leanprover/lean4:v4.34.1. Check the index and the full working-tree status, including untracked material. The reviewed baseline has a clean tracked tree and 17 author-owned untracked entries. If the starting point has changed, report the discrepancy before changing the checkout.

The mathematical specification is docs/m2_plateau_first_contact_report.md §§2, 3.1–3.3, 4 and 8. Its first-contact results are paper deductions. Commit 52d93f11 supplies the earlier Lean theorems. Start with Shadow.lean and EndStrip.lean in TurmiteLean/Highways/PlateauSeparation/, TurmiteLean/Highways/Plateau/Geometry.lean, and the Parity definitions those proofs use. The earlier review clarifications are already recorded.

Formalise the following conditional result. Let i and j be natural numbers with i % 2 = 1, j % 2 = 1, i < j and BlankReturnDataEq i j. These are the only collision hypotheses. BlankReturnDataEq is semantic equality of visited sets, entire rotor fields and complete stored stage records. Use the existing definitions, with the following notation in this commission.

    σ_r = lapIter r Parity.blank
    V_r = visitedIter r Parity.blank emptyVisited
    h_r = historyParity Parity.blank blank_blockAligned r
    δ   = PlateauSeparation.labelDifference i j
    M   = PlateauSeparation.returnMask i j
    S_k(x) ↔ M x ∧ visitCount σ_(i+k) x = 1

2. Two local laws and the H1 lemma

Prove both equivalences for every SymbolField σ and cell predicate T. The second is pointwise at every cell x.

    lapSymbols (toggleOn σ T) = toggleOn (lapSymbols σ) T
      ↔ ∀ x, T x → visitCount σ x ≠ 1

    rotorOf (lapSymbols (toggleOn σ T) x) ≠ rotorOf (lapSymbols σ x)
      ↔ T x ∧ visitCount σ x = 1

Neither law requires stage certificates. Use visitCount_toggleOn and the 0, 1 and 2 cases of visitCount. A double pass commutes with the low-bit toggle. Separately prove that H1 σ and H1 (toggleOn σ T) together imply ∀ x, T x → visitCount σ x ≠ 2. A double pass would force both symbols to have parity zero at x, whereas the toggle reverses parity there. At shifted actual stages obtain both H1 proofs from stageH1 and the field relation at the offset in hand.

3. Choose the contact before the shadow induction

Derive ∃ x, M x from field_eq_toggle and blank_stage_field_injective. Derive a single pass in the laps [i,j) from endpoint parity and the actual symbol update. At a mask cell the endpoint low bits differ. Summing the updates modulo two counts exactly the singly passed laps, because counts 0 and 2 contribute zero. An interval induction showing parity would be constant in the absence of single passes suffices.

Choose τ as the least k with ∃ x, S_k(x). Obtain i + τ < j from the interval witness and 3 ≤ τ from the inherited zero-count lemmas at offsets 0, 1 and 2. Choose τ using the lower segment alone. This makes its existence and minimality available before any claim about later pairs of fields.

4. Kernel statements for the same τ

Provide first_single_pass_shadow with the hypotheses and conclusions of §8 of the report. Include the following clauses directly or as named theorems attached to the very same least witness. In particular, the label and bound theorems must be usable together with the shadow.

    3 ≤ τ  and  i + τ < j.
    For every k < τ and every x with M x, visitCount σ_(i+k) x = 0.
    There exists x with S_τ(x).
    For every k ≤ τ, σ_(j+k) = toggleOn σ_(i+k) M.
    For every k ≤ τ, visitCount σ_(j+k) = visitCount σ_(i+k).
    For every k ≤ τ+1, V_(j+k) = V_(i+k).
    For every k ≤ τ+1 and every half-edge p, h_(j+k) p = h_(i+k) p + δ p.
    For every cell x, rotorOf (σ_(j+τ+1) x) ≠ rotorOf (σ_(i+τ+1) x) ↔ S_τ(x).

Start with field_eq_toggle. At k < τ the current field relation and the two H1 proofs exclude count 2 on M. Minimality excludes count 1. Use field_shadow_step for the next field relation. At τ the positive-count mask cells are exactly S_τ, so τ is also the first geometric contact. Apply the pointwise rotor law to this lap. Its nonempty discrepancy at τ+1 rules out even a different low-bit toggle mask at that endpoint.

Use visitCount_toggleOn and visited_shadow_step to reach the extra visited-set offset. For the actual labels use stageCertificate_eq_history, stageCertificate_succ_τ and lapLabels. While the tilings agree, the origin curves agree and both label updates add the same gammaParity at every half-edge. The update at τ gives the identity at τ+1 even though the rotors then differ. Equivalently, labelDifference (i+k) (j+k) = labelDifference i j throughout k ≤ τ+1. This identity uses only the actual labels and addition in Parity. Later admissibility of δ would require a separate argument.

5. Strengthened contact bounds

Derive a common positive rank m and both plateau memberships from odd_collision_same_plateau. Write b_m = Plateau.lastReturn m. Prove, for that rank and the same τ,

    i + τ + 2 ≤ j                  j + τ + 1 ≤ b_m.

For the first inequality, take a half-edge p with δ p = 1, obtained from M being nonempty and the definition of changeMask. For k ≤ τ, the common tiling, gamma_label for both actual certificates, and the equal origin labels of the same-parity returns i+k and j+k give δ = 0 on the common origin curve. Thus p receives no label increment in the lower laps from i through i+τ inclusive. Since h_i p and h_j p differ, the actual label update requires a later lap before j. This argument needs no component-persistence theorem.

For the second inequality, take q = b_m + 1 − j. If q ≤ τ+1, i+q lies in the plateau, while j+q = b_m+1. Transport the footprint presentation across V_(j+q) = V_(i+q) and apply plateau_correspondence in the converse direction. Supply the positive rank, positive indices and endpoint arithmetic explicitly.

Give the parity corollaries, writing e = τ % 2. They are i + τ + 2 + e ≤ j and j + τ + 1 + e ≤ b_m, since i,j are odd and lastReturn_even holds. Recover i + 6 ≤ j and j + 5 ≤ b_m. The gap of six was already known on paper. The plateau margin improves on five precisely when τ ≥ 5.

6. Preservation, verification and hand-back

Work on a fresh local branch from the verified HEAD. Record the issued commission and its time. Put new proofs in a sibling directory such as TurmiteLean/Highways/PlateauFirstContact/ so the existing end-strip statement generator continues to see exactly its original modules. Use fresh audit scripts and a fresh report/evidence stem such as m2_plateau_first_single_pass. An additive verifier stage or a separate driver may run the new checks. Preserve all existing Lean sources and statements, frozen M6 files (including its plan, validator, outputs, transcripts and hashes), historical reports and evidence, the toolchain, dependencies and author-owned untracked files.

Build the new modules explicitly with the pinned Lean. Run the repository verification in a fresh evidence destination and compare the nine inherited outputs byte for byte with docs/m2_plateau_end_strip_evidence/. Record the elaborated principal statements and audit all declarations by defining module, including private and generated auxiliaries. Use the established axiom policy and the pinned exporter and nanoda for a focused check from an isolated final-source snapshot. Reconcile export roots with the audited declarations, check the dependency closure and record hashes, coverage, checker result and positive/negative controls. Use conservative serial M2 resources. Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts.

Keep all reasoning symbolic. Exclude new concrete-stage evaluation, including scratch probes, empirical runs, simulations, Golly, remote or M5 work, and Addendum 4. Leave the Turmites and vant-hunts reference trees untouched. Defer shifted-record classification, support-component persistence and terminal sliding. A shifted discrepancy gives no contradiction to the original data equality. Collision existence and determination on R remain open.

In the hand-back, map each target to its checked declaration, give its hypotheses and exact offset range, and distinguish newly run checks from inherited evidence. If a target fails, identify the first missing implication and label any partial theorem precisely. Verify the final diff and preservation against the starting baseline. On completion, make one local commit by explicit paths for the scoped files. Stop at this milestone, with no push, tag, amend or default-branch change.
