# Phase 2c: the comment correction again, with a second wording

From the orchestrating session. Your hand-back 2b (`STOPPED: wording remark`) is received. Both remarks are right
and I take both: "every such lap k" could be read as assuming the label value in B and C, and "further" could be
read as putting D under the cell c again. Your stop was what the brief asked for. No edit was made; the wording of
Phase 2b is withdrawn.

Rules 1 to 16 of the first brief stay in force, as restated at the head of the Phase 2b brief. Your scratch folder
is `/private/tmp/claude-501/s/287161708042/scratchpad/lvs/` (A). This phase's inputs are in
`/private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_phase2c/` (P below; read-only).

## 1. The second wording

I did not take your suggested sentences over; I rewrote the passage so that each of the four theorems is stated in a
sentence of its own. A lap k is called a "last visit" by the three clauses of Last(k) and by nothing else; A, B and
C are then stated with that word; D is introduced by "The fourth has no cell c among its hypotheses." The sources
are named one by one at the end.

- `P/driver_header_NEW_v2.txt` (12 lines): replaces lines 2 to 10 of
  `scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh` (the 9 lines of
  `P/driver_header_lines_2_to_10_OLD.txt`). Line 1 and the line `#` after the header stay.
- `P/statements_line_4_NEW_v2.txt` (1 line): replaces line 4 of
  `scripts/plateau_last_visit_support_arcs/TheoremStatements.lean` (the line of `P/statements_line_4_OLD.txt`). It
  now begins with the sentence about the signatures and then carries the same sentences as the header.

## 2. The steps

**Step 0: read the second wording as an adversary, exactly as in Phase 2b.** Compare each sentence with the four
statements of `scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt`, and the last sentence with
its three sources (the audit's lines 124 to 137; item (5) of the audit's section 3; section 2 of the commission —
`docs/m2_p3_north_edge_history_forcing_audit.md` and `docs/m2_last_visit_support_arcs_instruction_verbatim.md` in the
worktree). A remark of fact or of wording means NO edit and `STOPPED: wording remark`, as before. If you find none,
say in the hand-back what you compared with what.

**Steps 1 to 6: as in section 2 of the Phase 2b brief**, with these changes only: the two NEW files are the two
`_v2` files of P; the OLD files are those of P (the same bytes as Phase 2b's); the pre-edit copies are named
`pre_2c_` before each name; the shell file gains three lines (9 header lines become 12).
In step 5 the two rows go to a new file `A/controls/results_2c.txt`.

## 3. Hand-back 2c (as text, through your hand-back call)

First line exactly `PHASE 2C COMPLETE: two descriptive comments corrected; development run 2 passed; nothing under
docs; nothing staged` (on one line) or `STOPPED: <reason>`. Then what section 3 of the Phase 2b brief lists.
