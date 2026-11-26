# Go-ahead — Phase 2 resumed: the re-pinned section (fourth version)

Your three findings W1, W2 and W3 are accepted, each with the replacement you proposed, word for word. Your stop was
right. `IN2B` = `SP/pes_inputs_phase2b` (read-only): this note; `append_section_v4.md`; `edits_append_2.txt` (the
three replacements as old/new blocks).

THE PINNED TEXT is now `IN2B/append_section_v4.md` = v3 with exactly those three replacements: 22 lines, 15,796
bytes, sha256 `5c1d604911295b286de1e59bdd1d940deb1b9797055564dcaed2944a478def13`; my check: 47 tagged quotations,
none failing. The appended report must have 49,855 bytes.

Your two notes: the evidence references (the draft and my edits; the byte copy of the review record) will be made
true before the commit — the files go into `docs/m2_plateau_end_strip_evidence/` in the later phases; I have noted
both. The two claims of my note that the text leaves out stay out.

## Step 0b — before the append
By a script: v4 must equal v3 with exactly your three proposed replacements (each old text once in v3); run your
quotation check on v4. If v4 is not that, STOP. Stopping rule from here on for texts of mine: a MATERIAL finding
(a statement that is false or unsupported) stops the placement; a WORDING finding is written into your findings file
and into the hand-back, and you go on.

## Step 1 — the append
As in `IN2/go_ahead_phase2.md`, step 1, with the new figures: a `date -u` reading first, in a command of its own
(the append must run on 2026-11-26 GMT; on 27 November STOP); ONE script run, alone in its command, that checks the
report's sha256 `8c759a394ef3e13fb75bc6c06b81de489d5cb76cf68f4dc006c1edc391f89906` (34,059 bytes), checks the pinned
file's sha256 above and appends exactly its 15,796 bytes, checks that the result has 49,855 bytes and that its first
34,059 bytes keep the old sha256, and prints the new size, line count and sha256.

## Then steps 2–6 of the brief and Hand-back 2
With the notes of `IN2/go_ahead_phase2.md` ("Steps 2–6 — as in the brief, with these notes"). All rules stay in
force: ONE tool call per message; the leading `cd` and no other; `nice -n 19` on every lean/lake run, one at a
time; no concrete stage constructed or evaluated; a harness refusal means STOP. Do not start Phase 3.
