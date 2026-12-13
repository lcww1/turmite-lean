# Phase 2d: the comment correction, third wording

From the orchestrating session. Your hand-back 2c (`STOPPED: wording remark`) is received. Both remarks are right
and I take both: in line 4 "They" had no fitting antecedent, and "its section 3" could be read as the commission's.
No edit was made; the wording of Phase 2c is withdrawn.

Rules 1 to 16 of the first brief stay in force, as restated at the head of the Phase 2b brief. Your scratch folder
is `/private/tmp/claude-501/s/287161708042/scratchpad/lvs/` (A). This phase's inputs are in
`/private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_phase2d/` (P below; read-only).

## 1. The third wording

Changes against the second wording, all of them in the subjects and the references, none in what is said of the
four theorems:

- The count sentence now has the theorems as its subject: "The four public theorems of the two modules are about a
  pair ..." in the header, "The four theorems are about a pair ..." in line 4 (no "They"; line 4 does not name the
  modules).
- "Three of the four concern ...; in these three ..." (no "them").
- (D) ends "do both entry sides of the cell carry the label difference 1".
- The source sentence names each document: "... in item (5) of section 3 of that audit; D and an argument for D are
  stated in section 2 of the commission."

The files:

- `P/driver_header_NEW_v3.txt` (13 lines): replaces lines 2 to 10 of
  `scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh` (the 9 lines of
  `P/driver_header_lines_2_to_10_OLD.txt`). Line 1 and the line `#` after the header stay.
- `P/statements_line_4_NEW_v3.txt` (1 line): replaces line 4 of
  `scripts/plateau_last_visit_support_arcs/TheoremStatements.lean` (the line of `P/statements_line_4_OLD.txt`).

## 2. The steps

**Step 0: read the third wording as an adversary, as before** (each sentence against the four statements of
`scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt`; the last sentence against its three
sources; every pronoun and every "the four", "these three", "that audit", "the commission" against what it can
refer to). A remark of fact or of wording means NO edit and `STOPPED: wording remark`. If you find none, say in the
hand-back what you compared with what.

**Steps 1 to 6: as in section 2 of the Phase 2b brief**, with these changes only: the two NEW files are the two
`_v3` files of P; the OLD files are those of P (the same bytes as Phase 2b's); the pre-edit copies are named
`pre_2d_` before each name; the shell file gains four lines (9 header lines become 13). In step 5 the two rows go
to a new file `A/controls/results_2d.txt`.

## 3. Hand-back 2d (as text, through your hand-back call)

First line exactly `PHASE 2D COMPLETE: two descriptive comments corrected; development run 2 passed; nothing under
docs; nothing staged` (on one line) or `STOPPED: <reason>`. Then what section 3 of the Phase 2b brief lists.
