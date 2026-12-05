58,61c58,65
< shows the subagent's thirteen commands that start Lake, Lean, the verifier or a focused driver, each with
< `nice -n 19` in front and each ended before the next began; the session's ran before the subagent's first phase or
< between two of its phases, by the stamps of the session's record (item O of its figures,
< `process/briefs/phase5/session_figures_addendum.txt`). Outside these items the session ran `lake --version` once,
---
> shows fourteen Bash commands of the subagent that start Lake, Lean, the verifier or a focused driver, fifteen starts
> in all, each start with `nice -n 19` in front and each command ended before the next began. One of the fourteen
> belongs to its controls and starts the new driver twice (C15 and C16); the driver refused at its guard both times
> (`subagent/controls/results.txt`). The listing reads the subagent's Bash commands: a process started inside a
> script file would not be seen by it. The session's commands ran before the subagent's first phase or between two of
> its phases, by the stamps of the session's record (item O of its figures,
> `process/briefs/phase5/session_figures_addendum.txt`; the session's listing of its own commands is
> `orchestrator_checks/my_process_commands_output.txt`). Outside these items the session ran `lake --version` once,
123,124c127,129
<   controls and the three runs above. Its files are under `subagent/`; the captured outputs and the start and end
<   files of its three runs are in `verify_parity_output.txt`, `parity_run/`, `focused_f2_f3_run/` and `focused_run/`.
---
>   controls and the three runs above. Its files are under `subagent/` and `process/subagent_staging/`; the captured
>   outputs and the start and end files of its three runs are in `verify_parity_output.txt`, `parity_run/`,
>   `focused_f2_f3_run/` and `focused_run/`.
150,151c155,157
<   (`subagent_process_commands_output.txt`, made by `subagent_process_commands_trf.py`); the searches for `#eval`
<   and `#reduce` (`no_eval_check_output.txt` and, before
---
>   (`subagent_process_commands_output.txt`, made by `subagent_process_commands_trf.py`) and the like listing of the
>   session's own commands (`my_process_commands_output.txt`, made by `my_process_commands_trf.py`); the searches for
>   `#eval` and `#reduce` (`no_eval_check_output.txt` and, before
