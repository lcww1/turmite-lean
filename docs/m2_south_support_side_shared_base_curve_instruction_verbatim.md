# Commission — the south support side of c★ and a shared base curve at v = u + ρ + 2 (recorded verbatim)

Issued 2026-12-06 22:43:01 GMT (the session record's stamp on the author's message: 22:43:01.729Z). In the session record the author's message is one string: two line breaks, then the harness's pasted-content tags enclosing 62 lines, then one line break; it holds no typed words of the author outside the tags. The 62 pasted lines are the prompt; none of them is a code-fence line. The orchestrating session (Claude Fable 5.2) extracted them from its own session record by script at 22:43:33 GMT: 62 lines, 8,615 bytes, sha256 `ca31e779f775182c8c3b70f9fba04ae1be29959cf01829dd1fb66149b6527369`. They are reproduced below the rule from that extraction by script; the session did not retype them. The session takes the author's sending of the text as its issue. Everything above the rule is the session's own header; everything below it is the author's text.

The commission's first paragraph reports an independent review: it "accepts the lower-row theorem at 1084a422924579ab3e9b03bb0c242cd0d50d0721" and "also traces the paper proof of δ⟨c★, south⟩ = 1 without slide failure". The session has that review only through these two sentences of the commission: no review text was given to it.

The commission says "No push, tag or amend." Its baseline, commit `1084a422924579ab3e9b03bb0c242cd0d50d0721`, and the seven commits before it on the same line (`487ffcd11f38bab625d25d65bd7c666d5d6701fd`, `7a95453df0f53d9198a1a13a4c63502d37d3c60f`, `d1a25f270b56f988d84e54ae7ff584ecab3006e4`, `0b4e7273aab33e7ae6c0e531bb8128e4a28eac67`, `63bfd4437c6694ab72dbea663298bc610b8e2cb2`, `77ae97f66a7d4623e5ff72fc4132260f386ae74f`, `c03ea00f83c2d42f44735a39f07b6981ace8e0c4`) are local commits of the eight previous milestones: at 22:48:13 GMT none of the 87 remote-tracking branches contained any of the eight, and the session pushes nothing without a new typed word of the author.

Recorded 2026-12-06 22:49:31 GMT (the time this header was composed; the file was placed in the repository by the session's next command) by the orchestrating session, before any brief for a subagent and before any line of a Lean module or of the report was written. This chat is the one that orchestrated the previous milestone (the commit `1084a422924579ab3e9b03bb0c242cd0d50d0721`); by its own session record its context was compacted nine times between the previous commission's stamp and this one's (the first of the nine at 11:40:48 GMT, the last at 17:20:01 GMT) and once more at 22:46:41 GMT, three minutes and forty seconds after this commission's stamp, and it works from its notes, its scratch files and the files on disk. What preceded this record, by its own account (times from its session record's stamps, from the reflog and from its tools' own output). At 22:43:33 GMT it made a new scratch folder and extracted the commission. At 22:43:44 GMT it displayed, read-only, HEAD `1084a422924579ab3e9b03bb0c242cd0d50d0721` on `lean/m2-lower-row-separation-equality-case-2026-12-06`, its one parent `487ffcd11f38bab625d25d65bd7c666d5d6701fd`, `lean-toolchain` reading `leanprover/lean4:v4.34.1`, the working tree's status (17 entries, all untracked: the author's), nothing staged and no tracked file modified, 9,982 tracked paths, of them 822 Lean sources and 1,321 under `docs/m6_*`, the machine (an Apple M2, model identifier Mac14,2), 4 tags, 108 local branches and no stash entry. At 22:47:11 GMT it read `AGENTS.md` whole (99 lines; the commission: "Read AGENTS.md."). Between 22:47:17 and 22:47:28 GMT it hashed the 9,982 tracked files, the 9,261 tracked files of the 113 evidence and archive directories under `docs`, and the author's 1,514 untracked files; the digest of that list is `e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c`, as the commission states, and the list is identical to the previous milestone's. These counts agree with the commission's figures (9,982 inherited paths, 822 Lean sources, 1,321 paths under `docs/m6_*`, 113 archive directories with 9,261 files, a private baseline of 1,514). The path list of the untracked files stays in the session's scratch folder and is not placed in the repository. At 22:47:41 GMT it displayed that no local branch name began `lean/m2-south`, that no name in `docs` carried `south`, and the last twelve lines of the root import file `TurmiteLean.lean`. At 22:47:47 GMT (the reflog's time) it created the local branch `lean/m2-south-support-side-shared-base-curve-2026-12-06` at the verified commit, alone in its command. At 22:47:51 GMT: HEAD unchanged, on the new branch; 17 status entries, all untracked; 109 local branches. Between this commission's arrival and this record the session read no report of an earlier milestone and, apart from those twelve lines, no Lean source. It ran no Lean, Lake, verifier, exporter or nanoda command and used no network; the pinned toolchain is therefore verified so far only by the tracked `lean-toolchain` file, and the installed toolchain's own version line belongs to the evidence of this milestone.

---
M2 Claude Code commission — The south support side of c★ and a shared base curve at v = u + ρ + 2

Work on the M2 in /Users/liamwelsh/Claude/turmite-lean. The independent review accepts the lower-row theorem at 1084a422924579ab3e9b03bb0c242cd0d50d0721, sole parent 487ffcd11f38bab625d25d65bd7c666d5d6701fd. It also traces the paper proof of δ⟨c★, south⟩ = 1 without slide failure. Formalise that result first, then use it to prove the shared-curve corollary in Lean. The proof guide is docs/m2_lower_row_separation_equality_case_report.md §5, especially the premise left open at lines 262–287.

Read AGENTS.md. Verify HEAD, parent, tracked worktree, index, private baseline and leanprover/lean4:v4.34.1. Start a fresh local proof branch from the verified commit.

1. The two public theorem contracts

Use the actual blank trajectory. Throughout, u and v are odd natural return indices, u < v, and BlankReturnDataEq u v holds. Use the following abbreviations for existing objects.

  t(i) = returnTime Parity.blank blank_blockAligned.finiteRotorSupport i
  F = walkFootprint Parity.blank (t u) (t v)
  Tᵢ = tiling (lapIter i Parity.blank)
  δ = labelDifference u v
  TopRight F c = c ∈ F ∧ (∀ d ∈ F, d.2 ≤ c.2) ∧
                  (∀ d ∈ F, d.2 = c.2 → d.1 ≤ c.1)

A. For every prescribed c★ : Cell satisfying TopRight F c★, prove

  δ ⟨c★, Side.south⟩ = 1.

The public contract uses only the common return hypotheses and TopRight. Derive the single departure, mask membership and arc facts used by your proof. Keep ρ, the gap equality and the outcome of the +2 slide out of A's hypotheses.

B. Additionally assume FirstSinglePass u v ρ and v = u + ρ + 2. For the same prescribed c★ satisfying TopRight F c★, prove

  ∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧
    δ ⟨y,b⟩ = 1 ∧ Tᵤ.CurveConnected ⟨c★, Side.south⟩ ⟨y,b⟩.

Apply A inside B. Discharge support, persistence, lap membership and attachment in Lean. Both contracts must work without a failed slide or a lower bound on ρ. Check them with separately written Lean examples. Include an example that obtains the existing c★ from topRight_cell_ne_first_contact and applies both results to that very witness. This binds the label and the shared curve to the one-departure cell known to differ from every first-contact cell.

2. Route to the south-side label

• A uses the actual half-open interval [t(u), t(v)). One way to obtain the departure count for the prescribed cell is firstSinglePass_exists followed by topRight_cell_ne_first_contact. Identify its witness with c★ by the row maxima in both directions, then the column maxima on their common row. The public existential in returns_even_cell_raised alone does not identify c★.
• W_symbols_interval and W_returnTime_symbols turn the single departure into a symbol increment of one at c★. The symbol therefore changes. By field_eq_toggle and toggleOn_of_not, c★ lies in returnMask u v.
• The row maximum excludes c★’s north neighbour from F. The column maximum excludes its east neighbour. For every move in the interval, place both endpoints in F using cell_mem_walkFootprint and succ_mem_walkFootprint. The final move lands at the common return cell. Use crossesAt and W_counters_eq_moves (TurmiteLean/Parity/History.lean) to show the north and east counters are unchanged between the two returns. Convert those counter equalities to δ = 0 on the two named sides.
• Mask membership distinguishes the two entry-arc labels. By labelDifference_admissible and arc constancy, the two zero sides must be paired together in Tᵤ. The south–west arc carries one. Prove the claimed value at the literal Side.south. The geometry is set out at docs/m2_rho_ge_four_reachability_anchor_audit.md:37. An equivalent checked argument is welcome.

3. Route to the equality-case corollary

Set r = u + ρ, q★ = ⟨c★, Side.south⟩ and C★ equal to its component in Tᵤ. Keep q★ fixed throughout.

• By A and historyParity_blank_const_off_gamma, some lap j in [u,v) has q★ on Γⱼ. By labelDifference_zero_on_gamma none through r does. Thus r < j < v, and equality gives j = r + 1. Apply onGamma_lap_confined to q★ on the next origin curve. Since q★ is off Γᵣ, OnCompanion and AttachedAt give a singly passed, exchanged site y and a side b off Γᵣ connected to q★ in Tᵣ.
• Justify tile agreement on every cell incident to C★ through Tᵣ. If such a cell z were visited at u + k with k < ρ, gammaCell_iff and labelDifference_zero_on_gamma would supply a side with δ = 0. Its side on C★ has δ = 1 by AdmissibleChange.constant_on_connected in Tᵤ. Show these values put z in the mask using the two base arcs and their entry sides. This contradicts zero_below. Zero visits keep each tile fixed by not_exchanged_of_zero and tiling_lap_of_not. Induct up to r. Apply connected_iff_of_agree with T = Tᵤ and T′ = Tᵣ to transfer the attachment connection back to Tᵤ. The agreement needed ends before the exchanges of lap r take effect.
• At this same y, the side b now has δ = 1, while a side traversed on Γᵣ has δ = 0. Deduce mask membership. Together with the attachment’s visit count of one this gives SinglePass u v ρ y. Apply topRight_cell_not_connected_lower_support at s = Side.south to rule out y.2 ≤ −1 and conclude 0 ≤ y.2.
• In the report, state the scope of the result. Equality requires even ρ by gap_bound_parity. At ρ = 4 it reads v = u + 6, and slide_requires_five already forces failure of the immediate slide in this special case. The witness y is existential at each pair satisfying the hypotheses. Existence of an actual equality pair, sharing for a prescribed upper contact, and the general same-side case remain open. Leave anchor and reachability audits for later.

4. Verification, preservation and hand-back

Use fresh sibling module paths, a verbatim record of this commission, one proof report and focused evidence. Build each new proof module explicitly and run the repository build serially on the M2. Capture the elaborated public types and independent contract examples. Follow the focused verification at 1084a422. Inventory every new proof-module declaration by defining module and exact kernel identity, including private and generated constants. Obtain an independent inventory from the compiled environment and reconcile it with the export roots. Export the dependency closure from an isolated snapshot of the final sources. Run pinned nanoda with the three-axiom policy (propext, Classical.choice, Quot.sound), the valid and negative controls, and a rejected proof-body mutation for each public target. Exclude sorry, admit, new axioms, native_decide and unsafe proof shortcuts. Retain actual commands, exit statuses, source and export hashes, root reconciliation and a verifiable manifest.

Run the four inherited drivers serially into separate fresh destinations outside every archive. Compare their standard outputs byte for byte with the 1084a422 blobs under docs/m2_lower_row_separation_equality_case_evidence/ as follows.

  scripts/verify_parity.sh                                          root, 14 outputs
  scripts/plateau_slide_failure/verify_plateau_slide_failure.sh       focused_f2_f3/, 5
  scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh     focused_top_right_cell/, 5
  scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh   focused/, 5

Make one additions-only local commit. Compare the final tree with 1084a422 by path, mode and blob. Preserve all 9,982 inherited paths, including all 822 Lean sources, all 1,321 paths under docs/m6_*, frozen M6 files, the toolchain, and all prior reports and evidence. The 113 inherited archive directories contain 9,261 files. Preserve their exact contents and add nothing inside them. Recheck the private baseline by the established content-list method. Report only its count and SHA-256, expected 1,514 and e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c.

Hand back the full commit and parent, added paths, both public names and exact types, the proofs of the closing-move and component-agreement steps, kernel and control results, and preservation totals. If a contract remains open, state the precise missing proposition and the strongest checked result.

No stage evaluation anywhere, including scratch, #eval or #reduce. No trajectory replay, empirical runs, simulation, Golly, M5 work or Addendum 4. Keep Turmites and vant-hunts read-only. No push, tag or amend. Stop for independent review.
