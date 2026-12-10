# Commission — all-gap visit criterion and public next-lap sharing (recorded verbatim)

Issued 2026-12-09 22:41:25 GMT (the session record's stamp on the author's message: 22:41:25.235Z). In the session record the author's message is one string: two line breaks, then the harness's pasted-content tags enclosing 56 lines, then one line break; it holds no typed words of the author outside the tags. The 56 pasted lines are the prompt; none of them is a code-fence line. The orchestrating session (Claude Fable 5.2) extracted them from its own session record by script at 22:42:07 GMT: 56 lines, 8,255 bytes, sha256 `2a78d437ea7243d1daad829a4cbbe8b167293085be7db2aef686960ead5751dd`. They are reproduced below the rule from that extraction by script; the session did not retype them. The session takes the author's sending of the text as its issue. Everything above the rule is the session's own header; everything below it is the author's text.

The commission's first paragraph reports an independent review: it "accepts the eight public theorems and kernel evidence at 0a9680affec2892970485187bed6015164346875". The session has that review only through this sentence of the commission: no review text was given to it.

The commission's last paragraph says "No push, tag or amend." Its baseline, commit `0a9680affec2892970485187bed6015164346875`, and the ten commits before it on the same line (`91357a8bafa38c51d3ad9a3112c0713e6395fc02`, `45687bc3426a63e9bbf700f2364a5ff0c5381ea6`, `1084a422924579ab3e9b03bb0c242cd0d50d0721`, `487ffcd11f38bab625d25d65bd7c666d5d6701fd`, `7a95453df0f53d9198a1a13a4c63502d37d3c60f`, `d1a25f270b56f988d84e54ae7ff584ecab3006e4`, `0b4e7273aab33e7ae6c0e531bb8128e4a28eac67`, `63bfd4437c6694ab72dbea663298bc610b8e2cb2`, `77ae97f66a7d4623e5ff72fc4132260f386ae74f`, `c03ea00f83c2d42f44735a39f07b6981ace8e0c4`) are local commits of the eleven previous milestones: at 22:44:03 GMT none of the 87 remote-tracking branches contained any of the eleven, and the session pushes nothing without a new typed word of the author.

Recorded 2026-12-09 22:44:49 GMT (the time this header was composed; the file was placed in the repository by the session's next command) by the orchestrating session, before any brief for a subagent and before any line of a Lean module or of the report was written. This chat is the one that orchestrated the previous milestone (the Lean milestone committed at `0a9680affec2892970485187bed6015164346875`); by its own session record its context was compacted fifty times up to this record, the last time at 21:54:04 GMT, after that commit, and it works from its notes, its scratch files and the files on disk. What preceded this record, by its own account (times from its tools' own output, from the reflog and from a file's modification time). At 22:42:07 GMT it extracted the commission into a new scratch folder. At 22:43:06 GMT it displayed, read-only, HEAD `0a9680affec2892970485187bed6015164346875` on `lean/m2-first-contact-visit-count-shortest-gap-sharing-2026-12-09`, its one parent `91357a8bafa38c51d3ad9a3112c0713e6395fc02`, `lean-toolchain` reading `leanprover/lean4:v4.34.1`, the working tree's status (17 entries, all untracked: the author's), nothing staged and no tracked file modified, 11,095 tracked paths, among them 830 `.lean` paths and 1,321 paths under `docs/m6_*`, 111 local branches and 4 tags. Between 22:43:15 and 22:43:27 GMT it hashed the 11,095 tracked files, the 10,354 tracked files of the 115 evidence and archive directories under `docs`, and the author's 1,514 untracked files; the digest of that list is `e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c`, as the commission states, and the list is identical to the previous milestone's. The path list of the untracked files stays in the session's scratch folder and is not placed in the repository. These counts agree with the commission's figures (11,095 inherited paths, 830 Lean sources, 1,321 paths under `docs/m6_*`, 115 archive directories with 10,354 files, a private baseline of 1,514). At 22:43:31 GMT (the reflog's time) it created the local branch `lean/m2-all-gap-visit-criterion-next-lap-sharing-2026-12-09` at the verified commit, alone in its command. At 22:43:36 GMT: HEAD unchanged, on the new branch; 112 local branches. At 22:44:03 GMT: 17 status entries, all untracked; nothing staged; 11,095 entries in the tree of HEAD; no stash entry; the machine an Apple M2 (model identifier Mac14,2). In the same command it read `AGENTS.md` whole (99 lines; the commission: "Read AGENTS.md."). Between this commission's arrival and this record the session read, of the repository's files, the header of the previous milestone's verbatim record and `AGENTS.md`; it read no Lean source and no report. It ran no Lean, Lake, verifier, exporter or nanoda command and used no network; the pinned toolchain is therefore verified so far only by the tracked `lean-toolchain` file, and the installed toolchain's own version line belongs to the evidence of this milestone.

---
M2 Claude Code commission — All-gap visit criterion and public next-lap sharing

Work on the M2 in /Users/liamwelsh/Claude/turmite-lean. Read AGENTS.md. The independent review accepts the eight public theorems and kernel evidence at 0a9680affec2892970485187bed6015164346875, sole parent 91357a8bafa38c51d3ad9a3112c0713e6395fc02. Verify that baseline, leanprover/lean4:v4.34.1, the tracked worktree, index and private baseline. Branch locally from the accepted commit.

1. Two public theorems at every admissible gap

Use odd return indices u and v of the actual blank walk, u < v, BlankReturnDataEq u v and FirstSinglePass u v ρ. Put r = u + ρ, σₘ = lapIter m Parity.blank, Tₘ = tiling σₘ, δ = labelDifference u v and t(i) = returnTime Parity.blank blank_blockAligned.finiteRotorSupport i. Prescribe c in F = walkFootprint Parity.blank (t u) (t v) with the same conjunction as ShortestGap.lean lines 224–232:

  c ∈ F ∧ (∀ d ∈ F, d.2 ≤ c.2) ∧ (∀ d ∈ F, d.2 = c.2 → d.1 ≤ c.1).

Fix q★ = ⟨c, Side.south⟩. The following abbreviations specify the contracts.

  Shares(c) ≡ ∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧
                δ ⟨y,b⟩ = 1 ∧ Tᵤ.CurveConnected q★ ⟨y,b⟩

  Visit(c)  ≡ ∃ z : Cell, ∃ s : Side, Tᵤ.CurveConnected q★ ⟨z,s⟩ ∧
                0 < visitCount σᵣ z

A. Publish Shares(c) ↔ Visit(c). This is the pairwise criterion in §4 of docs/m2_larger_gap_first_contact_shared_curve_audit.md. The visit is to the cell z. The side s witnesses incidence in the base tiling Tᵤ. The right-hand side has no row, mask, label, exchange or OnGamma condition on ⟨z,s⟩.

In the forward direction take z = y and s = b. In the reverse direction keep the supplied z and s as the sharing witnesses. Apply topRight_cell_south_support_side and labelDifference_admissible to get δ⟨z,s⟩ = 1 along the base connection. A positive visit to z supplies a side on Γᵣ by gammaCell_iff. Its label difference is zero by labelDifference_zero_on_gamma at offset ρ. Use the two values and base arc constancy to put z in returnMask u v. Apply mask_positive_iff_singlePass, then exclude z.2 ≤ −1 with topRight_cell_not_connected_lower_support on the same connection. A private pointwise lemma is a convenient way to retain those witnesses.

B. Publish OnGamma σᵣ₊₁ q★ → Shares(c) under exactly the same base hypotheses. The proof already exists as the private shares_of_onGamma_succ in TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean lines 222–256. Give its mathematical statement an ordinary importable public name in a fresh sibling module. The accepted module and its recorded inventory are to stay intact. One short route uses onGamma_lap_confined, rules out Γᵣ by δ(q★) = 1, obtains the companion attachment in Tᵣ, and transfers its connection to Tᵤ using tile agreement on the whole base component. The attachment cell then witnesses Visit(c), so A gives Shares(c). The private helpers at lines 129–219 are proof guides. Reuse public results where available.

Both contracts must elaborate with free u, v and ρ under the listed hypotheses. Omit gap equalities and inequalities, a lower bound on ρ, slide or terminal hypotheses, and any assumption selecting a sharing contact. Proving Visit(c) for every strict-gap pair remains an open problem outside this commission.

2. Correct both report passages

In the new report identify the two passages in docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md at 0a9680af and explicitly supersede their wording. Keep the baseline report, its manifest and the historical control files byte-for-byte. Use the following replacement text.

§6, lines 752–755:
“At 0a9680af the three public sharing statements classify the two alternatives at v = r + 3. The private lemma shares_of_onGamma_succ already proves at every admissible gap that q★ on Γᵣ₊₁ suffices for sharing. Which alternative occurs on the actual blank trajectory at v = r + 3, and whether every admissible pair with v > r + 3 shares, remain open. The sharing contact is existential. Existence of an admissible strict-gap pair and the base-anchor and terminal-pair questions remain open.”

§7.3, lines 915–916:
“The two C17 source scans passed after one required theorem was made private in each source copy. The separate C17 checker controls kept the original declaration evidence and removed the corresponding signature block. W10 rejected each of those copies. Given an otherwise consistent regenerated inventory missing the required public identity, W4 would reject it at the required-target check. The remaining scan passed with VisitCount.lean declaring a target short name from the other module.”

Cite subagent/controls/controls_prep.py lines 278–283 and 334–342 in the baseline evidence and scripts/plateau_first_contact_visit_count/check_outputs.py at W4 and W10. Identify the regenerated-inventory observation as a reading of the checker. Treat this as a reporting correction. The inherited verifier requires no change for this milestone.

3. Verification, preservation and hand-back

Add the fresh proof module or modules, the verbatim commission, one report and focused evidence. Write independent Lean contract examples that import both public names and exercise both directions of A and the implication B. Include the prescribed cell from topRight_cell_ne_first_contact and check that the same c and its literal south side appear throughout. Capture elaborated signatures. Build each new module explicitly and run the repository build serially on the M2.

Inventory all new proof-module constants, including private and generated declarations, by exact kernel identity, kind and defining module. Reconcile the focused evidence and export roots with an independent inventory from the compiled environment. From an isolated snapshot of the final sources, export the full dependency closure and check it with pinned nanoda, permitting only propext, Classical.choice and Quot.sound. Match the export to the compiled declarations. Include the valid, ill-typed and forbidden-axiom controls and one rejected proof-body mutation per new public target. Record commands, statuses, source and export hashes, and a manifest. Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts.

Run the six inherited drivers serially, each into a fresh destination outside all archives. For scripts/verify_parity.sh use a fresh ordinary directory under docs/ in a disposable checkout with a destination name that does not end in _evidence. Use separate fresh scratch destinations for the five focused drivers. Compare the 39 standard output files byte-for-byte to the blobs at 0a9680af under docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence/ before copying results into the new evidence. Use this mapping:

  verify_parity                  archive root, 14 standard outputs
  plateau_slide_failure          focused_f2_f3/, 5
  plateau_top_right_cell         focused_top_right_cell/, 5
  plateau_lower_row_separation   focused_lower_row_separation/, 5
  plateau_south_support_side     focused_south_support_side/, 5
  plateau_first_contact_visit_count   focused/, 5

Make one additions-only local commit. Verify the sole parent and compare trees by path, mode and blob. Preserve all 11,095 inherited paths, including 830 Lean sources, frozen M6, all 1,321 docs/m6_* paths and 10,354 files in 115 prior archives. Add nothing inside those archives. Recheck the private baseline by the established content-list method and report only its count and SHA-256, expected 1,514 and e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c. Hand back the commit and parent, public import path and exact types, both wording corrections, kernel and control results, inherited comparisons, preservation totals and any outstanding obligation.

No stage evaluation anywhere, including scratch, #eval or #reduce. No empirical runs, trajectory replay, Golly, M5 work or Addendum 4. Defer base-anchor and terminal reachability audits. Keep Turmites and vant-hunts read-only. Stop at the local commit for independent review. No push, tag or amend.
