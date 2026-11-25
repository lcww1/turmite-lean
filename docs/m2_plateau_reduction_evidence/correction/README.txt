correction/ - the review-correction section appended to docs/m2_growth_clock_integration_report.md

- correction_section_v1.md, correction_section_v2.md: the subagent's two drafts (Phase 1; v2 changes wording only).
- correction_section_v3.md: the orchestrating session's edit of v2 (four edits); these are the bytes the subagent
  appended to the report in Phase 2, step 1 (10,419 bytes).
- correction_section_v4_as_placed.md: the section as it now stands in the report (10,513 bytes).
- append_section.py and append_out.txt: the one append and its output.
- check_correction.py with correction_check_v1.txt, correction_check_v2.txt and correction_check_v3.txt (its checks of
  v1, v2 and v3), and check_correction_v2.py with correction_check_v4.txt (its check of the placed section against the
  committed 47,242-byte prefix): the subagent's quotation checks; each output includes the manual check it was given.

The two differences between correction_section_v3.md and correction_section_v4_as_placed.md, on lines 27 and 43, are
the orchestrating session's two edits, made at about 20:57 UTC as that session reports, after the append and with the
report's first 47,242 bytes untouched: correction_check_v4.txt finds their sha256
2332055623cb97806fa2887d6a681be21262f26c063651b5bc8df50be0266bf7 unchanged and the report equal to that prefix
followed by the placed section.
