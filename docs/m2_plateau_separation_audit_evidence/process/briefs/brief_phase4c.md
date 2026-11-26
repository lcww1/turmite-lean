# Brief for Phase 4c (M2 plateau separation audit) — from the orchestrating session

Your stop was right again. The Phase 4 brief (`IN4/brief_phase4.md`) stays in force — its rule changes and its steps
2 to 6 — EXCEPT as changed here. New read-only folder `IN4C` = `SP/psa_inputs_phase4c`: this file; `texts_v4/` (the
fourth versions of my four texts); `changes_v3_to_v4.txt` (my note on your third reading's two findings, then every
change from the third versions as a unified diff per text); `place/` and `MANIFEST.txt` — a NEW staging tree of 52
files. `IN4/place` and `IN4B/place` with their manifests are superseded: place nothing from them.

## What my review of your stop found
1. Conduct: my script audit of your transcript since the Phase 4b brief: 9 tool calls (3 Bash, 2 Read, 3 Write, 1
   hand-back); no message with more than one call, no error-flagged result, no second `cd`, no Lean or Lake run, no
   network, no git mutation, no write outside your scratch. The repository is unchanged (my script, 01:25:30): 20
   porcelain entries, nothing staged.
2. Your third findings file (`A/review_of_session_texts_pass3_v2.txt`, sha256 `32dd1019…d6f3`): read in full.
   P3-1 is accepted, but NOT with your count "Two more": a count is the same kind of claim that just failed. T1's
   appendix now says that the frozen pass is not the corrected text and lists the passages FOUND, "not claimed to
   be complete": your two (§0, line 9; line 112), the reconciliation's (§2.7 (i), line 57, with the "records" column
   of the table in 2.4, as section 3 of your reconciliation note says), and line 92, "the hypothesis hV of every
   earlier collision analysis" (your P2-3; I found it in the frozen pass by search). I checked each quoted phrase
   against the frozen file's line by script. P3-2 is accepted in substance without a per-reading enumeration.
3. To stop counts going stale: T2 says "the phases audited before this record" (no number); T4 says "read the
   session's texts before their placement" (no number of passes); T3 names your findings files and says that each
   says which versions its line numbers refer to — so say in your fourth file that its line numbers are of the
   fourth versions.
4. The evidence plan: 52 staged files (new in it: this brief and `process/changes_third_to_fourth.txt`) and twelve
   files that you add last (both versions of your third findings file, and your fourth).

## Step 1c — your FOURTH pass, limited to the changes (scratch)
Read `IN4C/changes_v3_to_v4.txt`. Confirm with your own diff that nothing else changed between `IN4B/texts_v3` and
`IN4C/texts_v4`. Check each changed or new sentence under the heads (a)–(f) of the Phase 3 brief; for the list of
the frozen pass's passages, check every quoted phrase and line number against your frozen file, and say whether
you know of a passage FOUND inexact in any reading or in the reconciliation that the list omits. Run your citation
script on the report (output `A/cite_check_main_final4_out.txt`). Write `A/review_of_session_texts_pass4.txt` in
the form of the earlier ones.
If there is ANY MATERIAL finding: STOP after writing the file and hand back; place nothing. WORDING findings do not
stop you: they are recorded in your file and reported.

## Steps 2 to 6 — as in the Phase 4 brief, with these names and numbers
- Step 2 (output `A/staging_check_out.txt`): `IN4C/place` against `IN4C/MANIFEST.txt` — 52 files, nothing else; the
  four texts in the tree byte-identical to `IN4C/texts_v4/`; the other checks as in the Phase 4 brief.
- Step 3: the two `cp -n` commands, each alone, with the sources under `IN4C/place/docs/…` (the report to
  `REPO/docs/m2_plateau_separation_audit_report.md`; the evidence folder, source WITHOUT a trailing slash, to
  `REPO/docs/`). Then the read-only check of the 52 placed files (output `A/placement_check_out.txt`).
- Step 4: your last files, each by ONE `cp -n`, alone, in this order — now eleven:
  1. `citation_checks/subagent_report_out.txt` ← `A/cite_check_main_final4_out.txt`
  2. `process/review_of_session_texts_pass1.txt` ← `A/review_of_session_texts_pass1.txt`
  3. `process/review_of_session_texts_pass1_v2.txt` ← `A/review_of_session_texts_pass1_v2.txt`
  4. `process/review_of_session_texts_pass2.txt` ← `A/review_of_session_texts_pass2.txt`
  5. `process/review_of_session_texts_pass3.txt` ← `A/review_of_session_texts_pass3.txt`
  6. `process/review_of_session_texts_pass3_v2.txt` ← `A/review_of_session_texts_pass3_v2.txt`
  7. `process/review_of_session_texts_pass4.txt` ← `A/review_of_session_texts_pass4.txt`
  8. `process/failures_and_reruns.txt` ← written by you now in `A`, as the Phase 4 and 4b briefs describe, with
     these additions: for the session, (S5) covers all your readings (from your own files; the third reading's
     material fault and its wording fault both lay in the session's new text); (S8) one more unflagged failure of
     the session — in a command stamped 01:25:47 a search with a bounded context was rejected by the search
     tool's pattern limits for each of six lines and printed error lines; nothing was written, and it was redone
     with a script (the completion record now names it); for yourself, the superseded first version of your third findings file.
  9. `process/subagent_clock.txt` ← `A/clock.txt`; 10. `process/subagent_conduct.txt` ← `A/conduct.txt`;
  11. `process/subagent_failures.txt` ← `A/failures.txt`.
- Step 5: the inventory command exactly as in the Phase 4 brief, LAST and alone. Expected: 62 lines (51 staged
  evidence files and your 11), the evidence folder then holding 63 files.
- Step 6: 22 porcelain entries expected (the author's 17, two ` M`, three `??`); nothing staged; HEAD still
  `f0f5a9ca…`; the evidence folder 63 files, each mode 644, no link, no forbidden suffix, every inventory line
  matching its file; `A/paths_to_stage.txt` 67 lines expected (2 modified, the verbatim record, the report, 63
  evidence files), sorted with `LC_ALL=C`. Then STOP. No `git add`.

## Hand-back 4c (concise)
First line `PHASE 4 COMPLETE: fourth reading written; 52 + 12 files placed; nothing staged` or `STOPPED: …`. Then as
the Phase 4 brief describes for Hand-back 4, with the fourth pass's findings.
