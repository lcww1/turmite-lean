# Commission — lower-row separation and the equality case v = u + ρ + 2 (recorded verbatim)

Issued 2026-12-06 11:40:48 GMT (the session record's stamp on the author's message: 11:40:48.056Z). In the session record the author's message is one string: two line breaks, then the harness's pasted-content tags enclosing 53 lines, then one line break; it holds no typed words of the author outside the tags. The 53 pasted lines are the prompt; none of them is a code-fence line. The orchestrating session (Claude Fable 5.2) extracted them from its own session record by script at 11:43:15 GMT: 53 lines, 8,050 bytes, sha256 `8d37eba13a7b9fcf3960ff58994a81fca9d30da922db25331bee61bc16170bdd`. They are reproduced below the rule from that extraction by script; the session did not retype them. The session takes the author's sending of the text as its issue. Everything above the rule is the session's own header; everything below it is the author's text.

The commission says "No push, tag or amend." Its baseline, commit `487ffcd11f38bab625d25d65bd7c666d5d6701fd`, and the six commits before it on the same line (`7a95453df0f53d9198a1a13a4c63502d37d3c60f`, `d1a25f270b56f988d84e54ae7ff584ecab3006e4`, `0b4e7273aab33e7ae6c0e531bb8128e4a28eac67`, `63bfd4437c6694ab72dbea663298bc610b8e2cb2`, `77ae97f66a7d4623e5ff72fc4132260f386ae74f`, `c03ea00f83c2d42f44735a39f07b6981ace8e0c4`) are local commits of the seven previous milestones: at 11:43:45 GMT none of the 87 remote-tracking branches contained any of the seven, and the session pushes nothing without a new typed word of the author.

Recorded 2026-12-06 11:45:19 GMT (the time this header was composed; the file was placed in the repository by the session's next command) by the orchestrating session, before any brief for a subagent and before any line of the Lean module or of the report was written. This chat is the one that orchestrated the previous milestone (the paper audit committed at `487ffcd11f38bab625d25d65bd7c666d5d6701fd`); by its own session record its context was compacted three times during that milestone and once more at 11:40:48 GMT, less than a second after this commission's stamp (the record's stamps: 11:40:48.056Z on the commission, 11:40:48.419Z on the compaction), and it works from its notes, its scratch files and the files on disk. What preceded this record, by its own account. At 11:41:31 GMT it displayed, read-only, HEAD `487ffcd11f38bab625d25d65bd7c666d5d6701fd` on `lean/m2-top-right-first-contact-shared-base-curve-audit-2026-12-05`, its one parent `7a95453df0f53d9198a1a13a4c63502d37d3c60f`, `lean-toolchain` reading `leanprover/lean4:v4.34.1`, the unfiltered working tree (17 entries, all untracked: the author's), nothing staged and no tracked file modified. At 11:41:38 GMT it read `AGENTS.md` whole (99 lines; the commission: "Read AGENTS.md."). At 11:43:45 GMT it displayed the machine (an Apple M2, model identifier Mac14,2), 9,510 tracked paths, 4 tags, 107 local branches, no stash entry, no local branch of the new name and no tracked or on-disk name in `docs` carrying `lower_row`. It copied the tools these steps needed into a new scratch folder. Between 11:43:53 and 11:44:04 GMT it hashed the 9,510 tracked files, the 8,797 tracked files of the 112 evidence and archive directories under `docs`, and the author's 1,514 untracked files; the digest of that list is `e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c`, as the commission states, and the list is identical to the previous milestone's. The path list of the untracked files stays in the session's scratch folder and is not placed in the repository. At 11:44:10 GMT (the reflog's time) it created the local branch `lean/m2-lower-row-separation-equality-case-2026-12-06` at the verified commit, alone in its command. At 11:44:17 GMT: HEAD unchanged, on the new branch; 17 status entries, the listing identical to the one it took at the start of the previous milestone; nothing staged; no tracked file modified; 108 local branches. Between this commission's arrival and this record the session read no report of an earlier milestone and no Lean source. It ran no Lean, Lake, verifier, exporter or nanoda command and used no network; the pinned toolchain is therefore verified so far only by the tracked `lean-toolchain` file, and the installed toolchain's own version line belongs to the evidence of this milestone.

---
M2 Claude Code commission — Lower-row separation and the equality case v = u + ρ + 2

Work on the M2 in /Users/liamwelsh/Claude/turmite-lean. Read AGENTS.md. Start from 487ffcd11f38bab625d25d65bd7c666d5d6701fd, sole parent 7a95453df0f53d9198a1a13a4c63502d37d3c60f. Verify the commit, tracked worktree, index, private baseline and pinned leanprover/lean4:v4.34.1 toolchain. Use a fresh local branch from that commit. The source for this commission is docs/m2_top_right_first_contact_shared_base_curve_audit.md. Deliver one Lean result, one paper corollary and two replacement passages.

1. Formalise lower-row separation

Use odd return indices u < v of the actual blank walk, BlankReturnDataEq u v and FirstSinglePass u v ρ. Write t(i) for returnTime Parity.blank blank_blockAligned.finiteRotorSupport i, F for walkFootprint Parity.blank (t u) (t v), Tᵢ for tiling (lapIter i Parity.blank), and δ for labelDifference u v. Use the actual half-open footprint. In the mathematical contract below, TopRight F c abbreviates

  c ∈ F ∧ (∀ d ∈ F, d.2 ≤ c.2) ∧ (∀ d ∈ F, d.2 = c.2 → d.1 ≤ c.1).

Publish a theorem which, together with the existing public topRight_cell_ne_first_contact, proves the following contract. Check the whole contract in an independently written Lean example.

  ∃ c★ : Cell, TopRight F c★ ∧
    departureCount Parity.blank (t u) (t v - t u) c★ = 1 ∧
    (∀ y : Cell, SinglePass u v ρ y → c★ ≠ y) ∧
    (∀ y : Cell, SinglePass u v ρ y → y.2 ≤ -1 →
      ∀ b : Side, δ ⟨y, b⟩ = 1 →
      ∀ s : Side, ¬ Tᵤ.CurveConnected ⟨c★, s⟩ ⟨y, b⟩).

Choose c★ once, before y, b and s. A public theorem for a prescribed top-right cell is equally suitable. Use every support side b at y and every side s at c★. Include rows y.2 = −1 and c★.2 = 0. Show how SinglePass supplies some support side at y from its mask conjunct. The proof applies uniformly in ρ, including ρ = 4, and requires no failed slide or support hypothesis at c★.

The fourth conjunct of blank_returns_classification (Parity/ReflectionReturns.lean) makes δ zero on every component meeting the mirror line. Apply this at ⟨y,b⟩. Use aboveLine_iff_of_connected_not_meetsLine (Parity/SymmetricPair.lean), orienting the connection from that half-edge. AboveLine reads 0 ≤ p.cell.2. Derive (0,0) ∈ F by taking the time t(u), using returnTime_lt_of_lt, atOrigin_W_returnTime and cell_mem_walkFootprint. The row maximum then gives 0 ≤ c★.2. These facts suffice for the contradiction. The earlier paper identification of c★’s support arc is unnecessary here.

2. Record the shared-curve corollary on paper

Fix an admissible pair as above, set r = u + ρ and assume v = r + 2. For this same c★, take q★ = ⟨c★, south⟩ and C★ its component in Tᵤ. Derive the following conditional conclusion in the report only.

  ∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧
    δ ⟨y,b⟩ = 1 ∧ Tᵤ.CurveConnected q★ ⟨y,b⟩.

• Cite the inherited paper argument for δ(q★) = 1, including c★’s mask membership and its south–west arc (docs/m2_rho_ge_four_audit_corrections_note.md §1). Give the source and proof status for each subsequent step.
• For this fixed half-edge, historyParity_blank_const_off_gamma and labelDifference_zero_on_gamma give a lap j with r < j < v and q★ on Γⱼ (parent audit §4, line 59). Equality forces j = r + 1. This uses only existence and the open interval.
• With q★ off Γᵣ and on Γᵣ₊₁, apply onGamma_lap_confined in its stated direction. Unpack OnCompanion and AttachedAt to obtain the singly passed, exchanged site y and an off-Γᵣ side b connected to q★ in Tᵣ. Cite and justify whole-component tile agreement through Tᵣ from claim A (audit lines 57 and 67). Use connected_iff_of_agree to transport that connection to Tᵤ. Identify δ = 1 on b by component constancy and δ = 0 on the traversed arc. Explain why this gives mask membership and SinglePass at y, and why lower-row separation forces 0 ≤ y.2.
• By gap_bound_parity, equality requires even ρ. In particular, ρ = 4 gives v = u + 6. Keep the odd-ρ parity-adjusted bound distinct. The conclusion supplies some sharing contact at each pair satisfying equality. Existence of an actual pair, sharing for a prescribed upper contact, and the general same-side case remain open. The argument supplies no base anchor, terminal-pair exclusion or identification c★ = x.

3. Supply two replacement passages in the new report

Quote the affected clauses with parent path and line, then give prose that can replace them while preserving the attribution of each result.

• Section 2, line 29, “a sweep of y's support arc”. The private singlePass_later_lap states that some later lap has positive visit count at y. Its proof finds a chosen base support half-edge ⟨y,s⟩ on that lap’s origin curve. The later tiling may pair that side differently. Use half-edge language throughout. If a deduction needs a particular prescribed side, apply the fixed-half-edge argument to that side.
• Section 5, lines 71–75, “equivalently, the lap u + ρ passes a cell of C★”. For a fixed admissible pair, some first-contact cell shares C★ via its support side if and only if that lap passes some cell incident to C★ (claim A and the paper premise δ(q★) = 1). For a named y, sharing implies a visit at y. A visit somewhere on C★ does not identify y. Use separate quantifiers in the replacement. State the mirror consequence conditionally at a given admissible pair as well.

4. Verification, preservation and hand-back

Add a fresh sibling Lean module, the verbatim commission, one report and focused verification evidence under new paths. Build the module explicitly and run the repository build. Capture the elaborated public type and the independent contract check. Follow the focused procedure of docs/m2_top_right_cell_first_contact_report.md. Inventory all new kernel declarations by defining module and exact kernel identity, including private and generated names. Reconcile export roots with an independently obtained inventory. Check axiom dependencies against propext, Classical.choice and Quot.sound. Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts. Export the dependency closure from an isolated snapshot of the final sources and run the pinned nanoda checker and its controls. Record actual commands, statuses and source/export hashes in fresh evidence with a manifest.

Run the inherited scripts/verify_parity.sh, scripts/plateau_slide_failure/verify_plateau_slide_failure.sh and scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh serially, each into a distinct fresh destination outside every prior archive. Compare their 14, five and five standard outputs byte for byte with the baseline blobs in docs/m2_top_right_cell_first_contact_evidence/ at its root, focused_f2_f3/ and focused/, respectively. Identify the independent evidence for the new theorem separately.

Make one additions-only local commit. Compare the final tree to 487ffcd1 by path, mode and blob. Preserve all 9,510 inherited paths, including frozen M6, all 819 Lean sources, the earlier audit and all 8,797 files in the 112 prior archive directories. Place no new paths inside those directories. Recheck the private baseline by the established content-list method and report only its count and SHA-256, expected 1,514 and e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c.

Hand back the full commit and parent, added paths, theorem name and exact type, verification and preservation results, the paper derivation with its dependencies, and the two replacement passages. Identify any unmet obligation precisely. Stop for independent review at the local commit. No push, tag or amend.

No stage evaluation anywhere, including scratch, #eval or #reduce. No empirical runs, trajectory replay, simulation, Golly, M5 work or Addendum 4. Keep Turmites and vant-hunts read-only.
