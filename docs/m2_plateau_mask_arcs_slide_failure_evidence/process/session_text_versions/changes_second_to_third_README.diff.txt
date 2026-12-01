66c66,67
<   each of the subagent's Phases 1, 2, 2b, 2c, 3, 4 and 5, and before the final placement (`check_*_output.txt`); the
---
>   each of the subagent's Phases 1, 2, 2b, 2c, 3, 4, 5 and 6, and before the final placement (`check_*_output.txt`);
>   the
76,81c77,84
<   placement and the commit came afterwards; the brief for the commit is not here): the briefs with what was handed
<   over at each (`briefs/`), the session's messages to the subagent (`messages_to_subagent.txt`), its clock
<   (`orchestrator_clock.txt`), its script audits of the subagent's record with the time lines, through its Phase 5
<   (`orchestrator_transcript_audits.txt`), its own failure list (`my_failures.txt`), its decisions on the subagent's
<   reading of this README and of the commit message (`session_decisions_on_readings.txt`), the first versions of
<   both texts (`session_text_versions/`), the scripts it used, the commit message (`commit_message.txt`), and
---
>   placement and the commit came afterwards; the brief for the commit is not here): the briefs (`briefs/`, with what
>   was handed over at Phases 4 to 6; what Phases 1 and 2b handed over lies, byte-identical, in
>   `orchestrator_checks/`, and the commission's text is the verbatim record), the session's messages to the subagent
>   (`messages_to_subagent.txt`), its clock (`orchestrator_clock.txt`), its script audits of the subagent's record
>   with the time lines, through its Phase 6 (`orchestrator_transcript_audits.txt`), its own failure list
>   (`my_failures.txt`), its decisions on the subagent's readings of this README and of the commit message
>   (`session_decisions_on_readings.txt`), the earlier versions of both texts (`session_text_versions/`), the scripts
>   it used, the commit message (`commit_message.txt`), and
84,86c87,89
< - **`subagent/`** holds the subagent's logs (`logs/`) and its files by phase (`phase1/`, `driver_development/`,
<   `controls/`, `runs_of_record/`), and the versions of the report's text with its reading of the session's two
<   texts.
---
> - **`subagent/`** holds the subagent's logs, with its later preflights, state checks and staging helpers
>   (`logs/`), its files by phase (`phase1/`, `driver_development/`, `controls/`, `runs_of_record/`), and the versions
>   of the report's text with its readings of the session's two texts (`text/`).
130c133
< - **The subagent**, by the session's script audits of its record through its Phase 5: five messages with two tool
---
> - **The subagent**, by the session's script audits of its record through its Phase 6: five messages with two tool
136c139,142
< - **The session**: `process/my_failures.txt` lists its own failures and faults in order.
---
> - **The session**: `process/my_failures.txt` lists its own failures and faults in order. Among them: the subagent
>   read this README and the commit message as an adversary before the placement and found twenty faults in the first
>   versions and two in the second (`subagent/text/`); the session's decisions on each are in
>   `process/session_decisions_on_readings.txt`.
