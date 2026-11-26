# Evidence of the M2 plateau-separation audit (small files only; no historical archive is duplicated)

- `codex_review_RESULT.json` — the orchestrating session's byte copy of the Codex review's result file that the
  commission names (951 bytes, sha256 `0a0ea5c7fa97660a97381a596b621630b4e445bc6c20d713bdb10cfd1c1d948b`). Read, not
  reproduced. The appended sections' `[RJ:n]` tags refer to its lines.
- `blind_pass_frozen.md` — the subagent's blind paper pass as frozen (sha256
  `fe2fa3268aa62f6e6b835351e9a6924f2161e2de6b3729e2db06a3f0a7c139ea`), made before it saw the session's note;
  `blind_pass_first_version.md` — its first version, superseded before freezing (a garbled count line, two
  placeholder quotations).
- `orchestrator_note_before_brief.md` — the session's own note, written before the subagent was briefed.
- `reconciliation_note.md` — the subagent's reconciliation of the two, written after its pass was frozen.
- `report_draft_v1.md` — the subagent's draft of the report, before the session's three edits.
- `appended_sections/` — the subagent's drafts (`…_v1.md`), the versions that were appended
  (`…_v2_as_appended.md`, with the session's edits), the subagent's comparison of the two versions, and its append
  script (the script printed its result and wrote no output file; its two runs are listed in
  `process/orchestrator_transcript_audits.txt`).
- `citation_checks/` — the two parties' quotation scripts and their outputs for the frozen pass, the appended
  sections and the report. The session's outputs name its scratch copy of `RESULT.json`, which is the file kept
  here as `codex_review_RESULT.json`.
- `process/` — the completion record; both parties' clock logs; the subagent's conduct and failure logs; the
  briefs; the session's baseline and preservation scripts and the latter's output; its script audits of the
  subagent's transcript, with the two scripts (`audit_phase.py`, `list_script_runs.py`); the subagent's findings on
  the session's texts, one file for each reading (`review_of_session_texts_pass1_v2.txt`, which replaces
  `…_pass1.txt`; `…_pass2.txt`; `…_pass3_v2.txt`, which replaces `…_pass3.txt`; `…_pass4.txt`), each saying which
  versions its line numbers refer to; `first_versions/` (the session's four texts as the subagent first read them)
  with the session's change lists `changes_first_to_second.txt`, `changes_second_to_third.txt` and
  `changes_third_to_fourth.txt` (its note on each finding and the differences), from which the later versions
  follow; `failures_and_reruns.txt`; the commit message as used.
- `evidence_inventory.txt` — SHA-256, size and path of every other file here, made with the script kept in the
  previous milestone's evidence (`docs/m2_plateau_reduction_evidence/process/make_inventory.py`).

Nothing here was produced by Lean, Lake, the repository verifier or nanoda: none was run in this milestone.
