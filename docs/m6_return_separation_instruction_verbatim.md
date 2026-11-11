# Commission — bounded Lean milestone: extremal-cell non-repetition and separation of actual return labels (recorded verbatim)

Received 2026-11-10, as the orchestrating session dates it (its clock: the author pasted the commission after the orchestrating session's relay of the previous milestone — its last clock entry before that relay reads 21:54:43 GMT — and before its preflight; no arrival timestamp exists; the orchestrating session's preflight at 23:12:27 GMT read HEAD `02eced84572bfa1460b7d3b5300b24cfd2c30ee6` on `lean/m6-actual-return-collisions-2026-11-10`, repository root `/Users/liamwelsh/Claude/turmite-lean`, 17 porcelain lines in normal mode, all `??` (`backups/` and sixteen `docs/postrelease_*` entries), and no modified or staged tracked file; it wrote the commission file at 23:12:48 GMT (the file's modification time); it counted 4,687 tracked files, 1,514 entries with `--untracked-files=all`, 63 local branches before the new one, four tags and no upstream; by 23:19:36 GMT it had hashed the baseline — the 57 evidence archives (the verifier's 56 `historical` entries plus `docs/m6_c2_recovery_evidence`), 477 files, and the 4,687 tracked files — and touched its protected-tree marker; it did not run `lean --version`; while preparing the milestone's brief it ran one scratch probe from inside the repository through `lake env lean` (23:22:35–23:22:39 GMT, exit 0, no diagnostic), in which the proposed statements elaborated as propositions and the finite case tables closed by `decide`; that probe proved none of the commissioned theorems and wrote nothing into the repository); recorded 2026-11-10 23:34:48 GMT, before any other work of the milestone, with branch `lean/m6-return-separation-2026-11-10` checked out at commit 02eced84572bfa1460b7d3b5300b24cfd2c30ee6. The milestone's agent confirmed that commit as HEAD on branch `lean/m6-return-separation-2026-11-10`, with repository root `/Users/liamwelsh/Claude/turmite-lean` (`git -C /Users/liamwelsh/Claude/turmite-lean rev-parse --show-toplevel`), at 2026-11-10 23:31:59 GMT (the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; `lean --version`, run inside the repository, printed `Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`; the pin in `lean-toolchain` is `leanprover/lean4:v4.34.1`); before that preflight, in commands that printed no clock time, it had confirmed the sha256 of its brief and the commission file's 140 lines, 6,420 bytes and sha256, and read the commission in full; between 23:32:10 and 23:32:49 GMT, in commands that printed no clock time, it checked that none of `docs/m6_return_separation_instruction_verbatim.md`, `docs/m6_return_separation_report.md` and `docs/m6_return_separation_evidence` existed, confirmed the collisions report's 40,946 bytes, 465 lines and sha256 (ba70ffec0cd5f78ae5b100bb70102b6dbf3d95d47bbb696b0b7a16bb65ea59ad), read the baseline counts in `docs/m6_c2_recovery_evidence/verify_parity_output.txt` (line 192 "Prepared signatures for 6022 named parity-certificate declarations.", line 194 "Kernel dependency audit passed for 10608 parity-certificate declarations.") and counted the 10,608 lines of `docs/m6_c2_recovery_evidence/kernel_axiom_audit.txt`, and, with `git ls-files` and `shasum -a 256 -c` run from inside the repository against the orchestrating session's lists, found the 57 archives' 477 tracked files present and unchanged (477 OK), 4,687 tracked files and 1,514 entries with `--untracked-files=all`; at 23:33:04 GMT it counted 64 local branches and four tags, read the branch's reflog entry (`branch: Created from HEAD`, 2026-11-10T23:19:46Z), and confirmed that the branch has no upstream, that `git diff --stat HEAD` and the index are empty and that `lean/m6-actual-return-collisions-2026-11-10` resolves to the same commit; between 23:33:25 and 23:33:29 GMT it found the 4,687 tracked files unchanged against the orchestrating session's list (4,687 OK). The commission's dedicated branch was created by the orchestrating session, not by the milestone's agent: it created `lean/m6-return-separation-2026-11-10` from that commit (the HEAD of `lean/m6-actual-return-collisions-2026-11-10`) at 2026-11-10 23:19:46 GMT with `git -C /Users/liamwelsh/Claude/turmite-lean switch -c lean/m6-return-separation-2026-11-10`, alone in its own command, after checking the toplevel, HEAD, the absence of modified tracked files and the absence of the branch (64 local branches after it); the milestone's agent ran no branch command. Up to this record, this agent never read, listed, wrote or ran anything in either protected tree (`/Users/liamwelsh/Claude/vant-hunts`, `/Users/liamwelsh/Claude/Turmites`). The record was written in the milestone's scratch directory at 2026-11-10 23:34:48 GMT and placed in the repository with one `cp`. The commission text below is appended by `cat` from the file supplied by the orchestrating session (140 lines, sha256 aeb9555aa53afd205e136575e65a5484c16d0b10b9ef7f1e26e065f44e29ef78), not retyped.

---

Begin a bounded Lean milestone: extremal-cell non-repetition and separation of actual return labels.

Work in /Users/liamwelsh/Claude/turmite-lean from reviewed baseline
02eced84572bfa1460b7d3b5300b24cfd2c30ee6.

Confirm HEAD, repository root and the unfiltered working tree. Preserve the author’s untracked material. Create a dedicated branch and record this commission verbatim with the clock time before substantive work. Target Git operations explicitly at the absolute repository path.

Preserve frozen M6 files, existing definitions and theorem statements, and every evidence archive. Keep /Users/liamwelsh/Claude/vant-hunts and /Users/liamwelsh/Claude/Turmites untouched. Use the pinned toolchain from the correct working directory.

No concrete trajectory or candidate evaluation, synthetic example, Golly run, extraction, empirical validation, push, tag, amendment of earlier commits or Addendum 4 work is authorised.

1. Append the report corrections first.

Append a labelled correction to
docs/m6_actual_return_collisions_report.md, preserving its existing bytes.

Correct the universal one-Bash-call-per-message claim. Check the original transcript if available; otherwise explicitly attribute the exception to the orchestrator’s review. Record the reported two read-only calls at 20:45:16 GMT without inventing further details.

Withdraw §3’s unqualified statement that nothing bounds how many laps can keep the visited set fixed. Record the following as a PAPER DEDUCTION from A0 and confinement:

For two returns with the same finite visited set D, m = |D|,
T_j - T_i < 2*m*4^m.

Explain that the inclusive interval contains T_j-T_i+1 distinct core states; symbols outside D are fixed, and Arrival permits two headings per head cell. This is not the old representative bound and is not yet a kernel-checked counting theorem.

Do not formalise that bound or the additional convex-corner avoidance deduction in this milestone.

2. Prove interval visit-count infrastructure.

Prove VISITS from Appendix B exactly, for arbitrary SymbolField σ₀:

∀ (σ₀ : SymbolField) (a n : Nat) (c : Cell),
  (W σ₀ (a + n)).symbols c =
    (W σ₀ a).symbols c +
      increment ((List.range n).countP
        (fun k => decide ((W σ₀ (a + k)).cell = c)))

Derive this from the actual step rule. Count departures at times
a through a+n-1, excluding the closing arrival.

Prove the finite-list extremal-cell lemma needed for the footprint:
a nonempty finite list of cells has a member maximal in the second
coordinate and then in the first, whose north and east neighbours
are absent. Derive nonemptiness and membership; do not assume an
extremal cell exists as an extra hypothesis.

Avoid adding dependencies unnecessarily.

3. Formalise the extremal-cell argument.

For a < b with equal endpoint head cell and heading, use the actual
footprint at times a through b-1.

Derive Arrival from the initial state and its preservation. Prove the
forced heading and rotor at every visit to the selected extremal cell.

Handle explicitly:
- a visit at time a, using the predecessor of the closing arrival;
- the last departure and closing arrival;
- a = 0;
- the extremal cell being the initial head cell;
- the checkerboard colour and direction conventions;
- unchanged symbols between successive visits.

Prove that this cell is visited once or twice, since three consecutive
visits would read s, s+1 and s+2, which cannot all have the same rotor.

Prove A0 exactly:

∀ (σ₀ : SymbolField) (a b : Nat), a < b →
  (W σ₀ a).cell = (W σ₀ b).cell →
  (W σ₀ a).heading = (W σ₀ b).heading →
  (W σ₀ a).symbols ≠ (W σ₀ b).symbols

No block-alignment, finiteness, visited-set, certificate or endpoint
rotor-equality hypothesis belongs in A0.

This is non-repetition of the core state (symbols, cell, heading).
An argument merely showing that counters differ does not prove it.

Also prove A1 exactly as stated in Appendix B: under endpoint rotor
equality, a cell is occupied exactly once in the interval, its initial
symbol parity is zero, and its final symbol is its initial symbol plus
one. Derive this from the extremal-cell result and the rotor table.

Do not extend the result to arbitrary WalkerState inputs without
accounting for Arrival.

4. Prove the recommended return theorem.

Prove REC with precisely these hypotheses:

∀ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i j : Nat), i < j →
  (∀ x, rotorOf (lapIter j σ₀ x) = rotorOf (lapIter i σ₀ x)) →
  ∃ e : LatticeHalfEdge,
    historyParity σ₀ hb i e ≠ historyParity σ₀ hb j e

Use the reviewed return-time identities and strict ordering. The route
through A0, returns_field and changedField_zero is sufficient.

Do not add oddness, reflection invariance, equal visited sets, equal
records, request existence or a nonzero-label premise.

Derive injectivity of the full stage symbol field at returns for a
block-aligned start, and its blank-start specialisation COR-FIELDS.

Keep the existing DeterminedByData definition unchanged. Explain the
paper consequence for distinct permitted-data collisions, but defer
formalising COR-BRIDGE and COR-DET.

5. Verify, report and stop.

Use additive modules and necessary integration edits, plus the
authorised append-only correction.

Before verifier writes, protect all 57 existing archives, including
docs/m6_c2_recovery_evidence. Confirm the baseline:
6,022 signatures, 10,608 kernel records, 477 archive files.

Run the established scratch refusal rehearsal, fresh-destination
verifier, signature and kernel-record inclusion checks, archive
preservation checks and scratch root-verifier comparison.

Check the commissioned statements against Appendix B, especially the
absence of extra hypotheses in A0, A1, VISITS and REC. Record every
verification attempt accurately.

Write a concise correspondence report separating:
- newly kernel-checked dynamical results;
- paper consequences;
- the still-open existence of distinct permitted-data collisions.

Report an obstruction rather than weakening a target silently.

Commit only authorised paths, without pushing or amending.

Stop before proving or refuting determination on R, constructing a
collision, formalising duration bounds or convex-corner avoidance,
changing C2/replay budgets, resolving U1, integrating recovery into
M6/M7, eliminating residual inputs, empirical execution or Addendum 4.
