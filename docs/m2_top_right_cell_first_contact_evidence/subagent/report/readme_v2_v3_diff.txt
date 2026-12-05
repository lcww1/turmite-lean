13,14c13,15
< One theorem in one new module, `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean`, kernel-checked by the
< pinned Lean 4.34.1: `topRight_cell_ne_first_contact`, a checked proof of the commission's statement contract. For
---
> One public theorem, with eight private helpers and fifteen auxiliaries that Lean generated, in one new module,
> `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean`, kernel-checked by the pinned Lean 4.34.1:
> `topRight_cell_ne_first_contact`, a checked proof of the commission's statement contract. For
55,58c56,63
< (`nanoda/scripts/common.py`, `nanoda/scripts/s02_build.py`). No two of these commands ran at the same time. Outside
< these items the session ran `lake --version` once, without `nice` (`process/my_failures.txt`, item 2). Where a path
< is written `<scratch>`, the run's destination or capture file lay in a scratch folder outside the repository, and
< byte copies are placed here.
---
> (`nanoda/scripts/common.py`, `nanoda/scripts/s02_build.py`). No two of these commands ran at the same time: the
> session's listing from its copy of the subagent's record (`orchestrator_checks/subagent_process_commands_output.txt`)
> shows the subagent's thirteen commands that start Lake, Lean, the verifier or a focused driver, each with
> `nice -n 19` in front and each ended before the next began; the session's ran before the subagent's first phase or
> between two of its phases, by the stamps of the session's record (item O of its figures,
> `process/briefs/phase5/session_figures_addendum.txt`). Outside these items the session ran `lake --version` once,
> without `nice` (`process/my_failures.txt`, item 2). Where a path is written `<scratch>`, the run's destination or
> capture file lay in a scratch folder outside the repository, and byte copies are placed here.
81,84c86,90
<    Its five outputs — the new theorem's checks, recorded apart from the inherited ones — are placed in `focused/`,
<    its captured output and its start and end files in `focused_run/`: the toolchain record, the kernel dependency
<    audit of every constant that the new module defines (the transcript), the identity stream with exact kernel
<    identities and dependencies, the table of kinds and defining modules, and the captured signature. The audit finds
---
>    Its five outputs — the new theorem's checks, recorded apart from the inherited ones — are the toolchain record,
>    the kernel dependency audit of every constant that the new module defines (the transcript), the identity stream
>    with exact kernel identities and dependencies, the table of kinds and defining modules, and the captured
>    signature; they are placed in `focused/`, the run's captured output and its start and end files in
>    `focused_run/`. The audit finds
132,133c138,140
< - **`orchestrator_checks/`** holds the session's other checks: the state check at the launch, after each phase and
<   before the placement (`check_*_output.txt`) and the digest of the private baseline list
---
> - **`orchestrator_checks/`** holds the session's other checks: the state check at the launch
>   (`check_at_launch_output.txt`), after each phase (`check_after_phase*_output.txt`) and before the placement
>   (`check_before_final_placement_output.txt`) and the digest of the private baseline list
141c148,151
<   (`olean_bytes_compare_output.txt`); the searches for `#eval` and `#reduce` (`no_eval_check_output.txt` and, before
---
>   (`olean_bytes_compare_output.txt`); the listing, from the session's copy of the subagent's record, of the
>   subagent's commands that start Lake, Lean, the verifier or a focused driver
>   (`subagent_process_commands_output.txt`, made by `subagent_process_commands_trf.py`); the searches for `#eval`
>   and `#reduce` (`no_eval_check_output.txt` and, before
197,200c207,211
<    directories (`check_*_output.txt`). The session did not single out the frozen M6 files that the commission
<    names: they are tracked paths of the parent and so lie in the list of 9,077. The comparison of the commit's tree
<    with the parent's by path, mode and blob is made by the session after the commit and reported to the author; it
<    cannot be in this folder.
---
>    directories (`orchestrator_checks/check_after_phase*_output.txt` and
>    `orchestrator_checks/check_before_final_placement_output.txt`). The session did not single out the frozen M6
>    files that the commission names: they are tracked paths of the parent and so lie in the list of 9,077. The
>    comparison of the commit's tree with the parent's by path, mode and blob is made by the session after the commit
>    and reported to the author; it cannot be in this folder.
214,215c225,226
< - **The subagent**, by the session's script audits of its record up to the hand-back of Phase 5
<   (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement): four
---
> - **The subagent**, by the session's script audits of its record up to the hand-back of Phase 6
>   (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement): five
217c228,229
<   Phase 4 and at 18:15:43 in Phase 5; two reads of the session's input files at 17:50:24 in Phase 5); four
---
>   Phase 4, at 18:15:43 in Phase 5 and at 19:07:00 in Phase 6; two reads of the session's input files at 17:50:24
>   in Phase 5); four
