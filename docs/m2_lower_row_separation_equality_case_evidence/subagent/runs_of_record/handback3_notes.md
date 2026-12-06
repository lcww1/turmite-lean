Notes for hand-back 3 (my own working notes; filled from displayed outputs only)

Step 0 (13:07:08 and 13:07:24 UTC):
- brief digest c838dd84...b2d8, 144 lines, 13992 bytes: matches.
- HEAD 487ffcd1..., branch lean/m2-lower-row-separation-equality-case-2026-12-06; status 20 lines, identical to Phase 2 step 5; diff --cached --stat 0 lines; diff --stat 0 lines.
- six frozen digests: all match section 1.
- freshness: (1) ls -la of the absolute EV path: No such file or directory, exit 1; (2) ls of docs/ filtered -i for the stem: exactly one name, m2_lower_row_separation_equality_case_instruction_verbatim.md; (3) git ls-files filtered: no match (grep exit 1); (4) ls -la of REC: empty directory (only . and ..); (5)-(7) ls -la of the three destinations: No such file or directory, exit 1 each.

Run 1: launched in the background (task display logged as H8); start and end times from record_parity_start.txt and record_parity_exit.txt.

Run 1 (displayed 13:11:45 and 13:11:53 UTC): start 13:07:37, end 13:11:19 UTC, exit 0, 1182 lines, last line verify_parity: PASS, 0 warning/error lines; EV holds exactly the fourteen names; all fourteen identical to the working-tree files AND to the BASE blobs; the run output equals PAR/verify_parity_output.txt line by line (1182 each, 0 differing).
Step 4 (13:12:11 UTC): 21 status lines (new: ?? docs/m2_lower_row_separation_equality_case_evidence/), diff --stat 0, diff --name-only BASE -- scripts 0, staged 0, six frozen digests unchanged.
Run 2 launched in the background after step 4 (the second H-display of a tasks/ path; not opened).

Run 2 (displayed 13:12:48 UTC): start 13:12:23, end 13:12:37 UTC, exit 0, 308 lines, last line verify_plateau_slide_failure: PASS, 0 warning/error lines; destination exactly the five names; all five identical to the working-tree files AND the BASE blobs (table record_table_f2f3.txt).
Run 3 launched in the background right after the run 2 report (tasks/ path displayed; not opened).

Run 3 (displayed 13:13:26 UTC): start 13:13:03, end 13:13:12 UTC, exit 0, 200 lines, last line verify_plateau_top_right_cell: PASS, 0 warning/error lines; destination exactly the five names; all five identical to the working-tree files AND the BASE blobs (table record_table_trc.txt).
Run 4 launched in the background right after the run 3 report (tasks/ path displayed; not opened).

To fill after each run: exit, last line, line count, warning/error lines, listing, table, comparisons.
