# Phase 3 — the final report text, and your reading of my two texts (plateau first-contact paper audit)

From the orchestrating session. The rules of the Phase 1 brief stay in force. `IN3` = `SP/pfc_inputs_phase3`
(read-only). No repository change in this phase: everything you write goes under `A`.

## What my audit of Phase 2 found
- Script audit of your transcript copy since 09:47: 56 tool calls, one per message, no error-flagged result, no Lean
  or Lake run, no network, no git mutation, no write outside `A`; the append ran alone in its command (09:54:43).
- My state check at 10:14:18: HEAD the baseline; 19 porcelain entries; the end-strip report 36,953 bytes, its first
  29,200 bytes with the baseline sha256, its last 7,753 bytes equal to the pinned v6 (`cmp`), file stamp 09:54:45;
  6,348 of 6,349 baseline tracked files unchanged, the 5,694 archive files and the author's 1,514 untracked files
  unchanged; nothing staged.
- I read `pfc_main_v6.md` in full and re-derived its arguments on paper; my citation check: 44 tagged quotations,
  0 failures. No MATERIAL finding; seven WORDING findings: `IN3/session_review_of_report_draft.txt`.
- Your two criticisms of my note are right; the note is placed in the evidence as it was written, and the
  reconciliation note records them.

## Part A — the report's final text
Make `A/pfc_main_v7.md` from v6 by a script of exact single replacements that applies F1 to F7 (if you disagree with
one, say why and leave that place as it is); write the replacements to `A/changes_main_v6_to_v7.txt` (OLD and NEW
blocks). Run your citation check and your word count on v7 (the commission's range under your stated rule), and your
pass over the changed sentences. Freeze v7 read-only and give me its lines, bytes and sha256, and the name of the
checker script and of its output file for v7.

## Part B — your adversarial reading of my two texts
`IN3/texts/evidence_README.md` (sha256 `6c11f1de709f42b0473d8e58004ebe5c76c3edd42ee5eb6f5fa54b42c3b8eacb`) and
`IN3/texts/commit_message.txt` (sha256 `fdab8fcbab37c506b251c04828c7eb648cb9a64b09ba71f632078623319436d4`).
`IN3/evidence_plan.txt` says which file goes where in the evidence folder (the README's "Files" section must agree
with it). Read every sentence against what you know and can check: your own logs and files, the sources, the
report, the commission. Give particular attention to every sentence that says who did what, to every count and
time, to every "no / none / never / every / only", and to the mathematical summary in the commit message (it must
say no more than the report proves, with the report's hypotheses). The message must be ASCII and must end with the
author's standing formula exactly as it stands there (three lines; do not propose changes to them — if you think
the Attribution line misfits this commit, say so as a finding for the author and I shall pass it on).
Write `A/review_of_session_texts.txt`: each finding with the file, the line, the words, why, and a proposed
replacement, classed MATERIAL (false, unsupported, or a claim about what was done that is not true) or WORDING; then
a list "checked and found correct" and a list "could not check" (what you had no source for — for instance my own
times and counts). Sentences about steps that have not happened yet (the placement by the session, the commit by
you) are forward statements: check that they are worded so as to be true when the folder is committed, and flag any
that cannot be.

## Hand-back 3 (concise)
First line `PHASE 3 COMPLETE: report v7 frozen; review of the session's texts written; no repository change` or
`STOPPED: …`. Then: v7's path, lines, bytes, sha256, word count, citation-check result, and how each of F1 to F7 was
applied; the findings on my texts, MATERIAL first, each in one or two lines; breaches, failures and harness displays
with clock readings; what you did NOT do. After this hand-back your logs are copied into the evidence as they stand,
so write your last log entries before handing back.
