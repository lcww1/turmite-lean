# Brief for Phase 4b (M2 plateau separation audit) — from the orchestrating session

Your stop was right. The Phase 4 brief (`IN4/brief_phase4.md`) stays in force — its rule changes and its steps 2 to
6 — EXCEPT as changed here. New read-only folder `IN4B` = `SP/psa_inputs_phase4b`: this file; `texts_v3/` (the third
versions of my four texts); `changes_v2_to_v3.txt` (my note on each finding of your second reading, then every
change from the second versions as a unified diff per text); `place/` and `MANIFEST.txt` — a NEW staging tree of 50
files. `IN4/place` and `IN4/MANIFEST.txt` are superseded: do not place anything from them.

## What my review of your stop found
1. Conduct: my script audit of your transcript since the Phase 4 brief: 10 tool calls (5 Bash, 2 Read, 2 Write, 1
   hand-back); no message with more than one call, no error-flagged result, no second `cd`, no Lean or Lake run, no
   network, no git mutation, no write outside your scratch. The repository is unchanged (my script, 01:17:00): 20
   porcelain entries, nothing staged; the report and the evidence folder do not exist.
2. Your second findings file (`A/review_of_session_texts_pass2.txt`, sha256 `21b4d6c4…6001`): read in full. P2-1 is
   accepted as proposed; I checked it in the sources — the fourth conjunct of `blank_returns_classification`
   (ReflectionReturns.lean:173–174) and `MeetsLine` (AxisIncidence.lean:48–49) displayed, `OnMirrorLine`
   (AxisEdges.lean:56) and `reflectCell` (Reflection.lean:45) as search lines. P2-2, P2-3 and P2-4 are accepted as
   proposed.
3. Changes of mine BEYOND your proposals (all in `changes_v2_to_v3.txt`):
   - T1 section 8, last item: it now names your second reading and what came from it;
   - T1 appendix, last paragraph: "nothing else in the pass changes" became "the reconciliation changed nothing else
     in the pass", followed by three sentences on line 112 of your frozen pass (the phrase, what is proved, the
     frozen file unchanged);
   - T2: two rows of the course table for Phase 4; the last-steps paragraph (a third reading; your third findings
     file); a paragraph on your second reading; in the paragraph on you, the count of your Hand-back 3 and line 112
     of the frozen pass; "four phases" audited;
   - T3: three passes; two change lists in `process/`;
   - T4: "three passes".
4. The evidence plan: 50 staged files (new in it: this brief, and my two change lists as
   `process/changes_first_to_second.txt` and `process/changes_second_to_third.txt`) and ten files that you add last
   (your third findings file is new among them).

## Step 1b — your THIRD pass, limited to the changes (scratch)
Read `IN4B/changes_v2_to_v3.txt`. Confirm with your own diff that nothing else changed between `IN4/texts_v2` and
`IN4B/texts_v3`. Check each changed or new sentence under the heads (a)–(f) of the Phase 3 brief — every statement
about you, every statement of the mathematics (the three sentences on line 112 above all), every number and time.
Run your citation script on the report (output `A/cite_check_main_final3_out.txt`). Write
`A/review_of_session_texts_pass3.txt` in the form of the first two.
If there is ANY MATERIAL finding: STOP after writing the file and hand back; place nothing. WORDING findings do not
stop you: they are recorded in your file and reported.

## Steps 2 to 6 — as in the Phase 4 brief, with these names and numbers
- Step 2 (output `A/staging_check_out.txt`): `IN4B/place` against `IN4B/MANIFEST.txt` — 50 files, nothing else; the
  four texts in the tree byte-identical to `IN4B/texts_v3/`; the other checks as in the Phase 4 brief.
- Step 3: the two `cp -n` commands, each alone, with the sources under `IN4B/place/docs/…` (the report to
  `REPO/docs/m2_plateau_separation_audit_report.md`; the evidence folder, source WITHOUT a trailing slash, to
  `REPO/docs/`). Then the read-only check of the 50 placed files (output `A/placement_check_out.txt`).
- Step 4: your last files, each by ONE `cp -n`, alone, in this order — now nine:
  1. `citation_checks/subagent_report_out.txt` ← `A/cite_check_main_final3_out.txt`
  2. `process/review_of_session_texts_pass1.txt` ← `A/review_of_session_texts_pass1.txt`
  3. `process/review_of_session_texts_pass1_v2.txt` ← `A/review_of_session_texts_pass1_v2.txt`
  4. `process/review_of_session_texts_pass2.txt` ← `A/review_of_session_texts_pass2.txt`
  5. `process/review_of_session_texts_pass3.txt` ← `A/review_of_session_texts_pass3.txt`
  6. `process/failures_and_reruns.txt` ← written by you now in `A`, as the Phase 4 brief describes, with these
     additions: for the session, (S5) covers your three readings (from your own files: the second reading's one
     material fault lay in your wording, kept by the session when it applied finding 9; its three wording faults,
     one in the session's text); for yourself, the count of your Hand-back 3 and line 112 of the frozen pass.
  7. `process/subagent_clock.txt` ← `A/clock.txt`; 8. `process/subagent_conduct.txt` ← `A/conduct.txt`;
  9. `process/subagent_failures.txt` ← `A/failures.txt`.
- Step 5: the inventory command exactly as in the Phase 4 brief, LAST and alone. Expected: 58 lines (49 staged
  evidence files and your 9), the evidence folder then holding 59 files.
- Step 6: 22 porcelain entries expected (the author's 17, two ` M`, three `??`); nothing staged; HEAD still
  `f0f5a9ca…`; the evidence folder 59 files, each mode 644, no link, no forbidden suffix, every inventory line
  matching its file; `A/paths_to_stage.txt` 63 lines expected (2 modified, the verbatim record, the report, 59
  evidence files), sorted with `LC_ALL=C`. Then STOP. No `git add`.

## Hand-back 4b (concise)
First line `PHASE 4 COMPLETE: third reading written; 50 + 10 files placed; nothing staged` or `STOPPED: …`. Then as
the Phase 4 brief describes for Hand-back 4, with the third pass's findings in place of the second's.
