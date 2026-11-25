# Superseded versions, kept as review evidence

The author's authorisation of the last corrections (`../process/author_authorisation_verbatim.md`) asks that the
superseded versions be preserved. They are inert copies; the files in force are
`docs/m2_growth_clock_integration_report.md`, `docs/m2_growth_clock_integration_completion_record.md` and
`../paper_audit/assemble_report.py`. Times are GMT on 2026-11-25.

| file here | what it is | SHA-256 (first 8) | in the repository |
|---|---|---|---|
| `m2_growth_clock_integration_report_v1.md` | report as first assembled by the orchestrating session | `1b75c8fd` | placed 01:29 by the subagent, replaced 01:37 |
| `m2_growth_clock_integration_report_v2.md` | after the six corrections that the subagent's first review called for | `b2442e52` | placed 01:37 by the subagent, replaced 06:22 |
| `m2_growth_clock_integration_completion_record_v1.md` | completion record as first written by the session | `4a2788fa` | placed 01:29 by the subagent, replaced 01:37 |
| `m2_growth_clock_integration_completion_record_v2.md` | after the first review | `e1389bfd` | placed 01:37 by the subagent, replaced 06:22 |
| `m2_growth_clock_integration_completion_record_v3.md` | after the second review; the version the author authorised by hash | `5b2c2a50` | placed 06:22 by the session, then updated to the version in force |
| `assemble_report_v1.py`, `assemble_report_v2.py` | the session's assembly script for the report, first and second versions | `4b5d66cd`, `267cac86` | placed 01:28 (in one copy of many files) and 01:38 by the subagent; replaced 01:38 and 06:22 |
| `commit_message_draft_v1.txt`, `commit_message_draft_v2.txt`, `commit_message_draft_v3.txt` | drafts of the commit message, never committed | `67ce2613`, `27768c2e`, `88ef8b4f` | — |

The version of the report in force is its third (`23320556…`), the one the author authorised by hash. The completion
record in force is the authorised third version with the update that the author asked for (the harness's refusal
and its resolution); `../process/make_record_v4.py` produces it from the third version and shows that nothing else
changed. What each review found is in the completion record, section 5, items (e) and (f), and in
`../failures_and_reruns.txt`.
