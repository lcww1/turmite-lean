#!/usr/bin/env python3
"""Orchestrator: apply the subagent's Phase 4 findings 15-28 to the completion record (v1 -> v2), and add what
happened after v1 was written. Every old text must occur once."""
import sys
SP = sys.argv[1]
t = open(SP + '/pr_final/m2_plateau_reduction_completion_record_v1.md', encoding='utf-8').read()
n = [0]
def rep(old, new):
    global t
    assert t.count(old) == 1, (old[:70], t.count(old))
    t = t.replace(old, new); n[0] += 1
# 15
rep("| 20:26:45 | The subagent, having checked the third version, appends it (57,661 bytes; prefix intact). |",
    "| 20:27:04 | The subagent, having checked the third version, appends it (57,661 bytes; prefix intact). |")
# 16
rep("| 21:16:56–21:20:52 | The verifier run of record: PASS. |",
    "| 21:16:57–21:20:09 | The verifier run of record (stamps of its output file; the subagent's clock readings around it: 21:16:44 and 21:20:52): PASS. |")
# 17
rep("| 21:21:17 | The subagent's inclusion check fails on a fault of the check itself; it stops as briefed; corrected check passes 21:22:39. |",
    "| 21:21:17 | The subagent's inclusion check fails on a fault of the check itself; a corrected check passes at 21:22:39; the subagent then stops as briefed (21:23:05). |")
# rows for what followed v1 (mine)
rep("""| 22:04:37 | The session's review of Hand-back 3. |

Later steps — the subagent's reading of this record and of the report on scratch copies, the placement of the last
files, the inventory and the commit — follow this record; what they found is in section 5 and in
`failures_and_reruns_addendum.txt`.""",
"""| 22:04:37 | The session's review of Hand-back 3. |
| 22:08–22:34 | Phase 4: the subagent reads the session's first versions of the report, this record, the commit message and the audit README on scratch copies: 10 material and 23 wording findings; no repository change. |
| 22:37:27 | The session's state check before the final files are placed (`process/check_before_final_placement_output.txt`); the findings applied (second versions). |

The last steps — the subagent's check of the second versions, the placement of the final files, the inventory, the
session's check before the staging, the staging and the commit — follow this record; what they add is in
`failures_and_reruns_addendum.txt` and in the session's hand-back to the author.""")
# 18
rep("| Conformance: `example : <fixed proposition> := @name` for the 35 targets; `rfl` for the 7 definitions | subagent, and separately the session | the theorems of the agreed names have exactly the propositions fixed before the work, up to definitional equality; the subagent's run adds a textual comparison of the elaborated types | — |",
    "| Conformance, the subagent's run: `example : <fixed proposition> := @name` for the 35 targets; their elaborated types printed and compared textually with the session's fixed output | subagent | the theorems of the agreed names have exactly the propositions fixed before the work, up to definitional equality | it does not compare the definitions |\n"
    "| Conformance, the session's run: the same 35 examples; `rfl` for the 7 definitions | session | the same, and the seven definitions are definitionally equal to the fixed text | — |")
# 19
rep("| The session's reading of the three modules | session | no hypothesis beyond the fixed statements; no evaluation beyond the initial state and rank zero | it is a reading, not a mechanical check |",
    "| The session's reading of the three modules | session | no hypothesis beyond the fixed statements; no evaluation beyond the initial state and rank zero | it is a reading, not a mechanical check |\n"
    "| Scan of the three modules (`phase2/scan.txt`) | subagent | no forbidden word and no `set_option`; every `decide`, `rfl`, `simp` and `omega` listed with its line and what it proves; those at a numeral index are the initial state, rank zero or the first hit of rank one | a pattern scan with annotations, not a proof check |")
# 20
rep("""(`orchestrator_checks/targets_fixed.lean.txt`), and checked to elaborate (nothing proved). Beyond the
   commission's list they contain: the six case lemmas of 4B in this packaging; `zeroGap_eq`;
   `presenting_length`; the six explicit-constant lemmas of section 6. The reductions 6A–6C are stated for every""",
"""(`orchestrator_checks/targets_fixed.lean.txt`), and checked to elaborate (nothing proved). Beyond the
   commission's list they contain `zeroGap_eq` and `presenting_length`; the three cases and the zero-gap warning
   that 4B asks for are packaged as six case lemmas, and the tracking of constants that section 6 asks for as six
   explicit-constant lemmas. The reductions 6A–6C are stated for every""")
# 21
rep("""4. **Imports.** `Geometry.lean` imports the library modules `EqualVisitedDuration` and `ReturnDataBridge`. The
   import closure of the new modules is therefore 167 modules and passes through one closed module,
   `ReplayTraversal`; nobody opened it; builds and the audit compile it as they compile every module.""",
"""4. **Imports.** `Geometry.lean` imports the library modules `EqualVisitedDuration` and `ReturnDataBridge`. The
   import closure of the new modules has 167 modules (`nanoda/`) and, through `EqualVisitedDuration`, passes through
   one closed module, `ReplayTraversal`; nobody opened it; builds and the audit compile it as they compile every
   module.""")
# 22
rep("""5. **An observation not appended.** The subagent found that the committed report's line 178 concludes `V_a = V_b`
   without `a ≤ b`. The session kept it out of the appended section (three corrections, attributed to the Codex
   review) and put it into the new report, section 1. Whether to append it is the author's decision.""",
"""5. **An observation not appended.** The subagent found that the committed report's line 178 concludes `V_a = V_b`
   without `a ≤ b`, left it out of its draft as not one of the three corrections
   (`correction/correction_check_v1.txt`) and reported it; the session kept it out of the appended section (three
   corrections, attributed to the Codex review) and put it into the new report, section 1. Whether to append it is
   the author's decision.""")
# decision 11 (mine): the Attribution line
rep("""10. **Nothing of the Codex review is asserted** beyond the author's statement of it.""",
"""10. **Nothing of the Codex review is asserted** beyond the author's statement of it.
11. **The commit message's Attribution line** is the author's standing formula for these milestones ("Written by a
    Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable 5.2
    session."). The subagent's reading found it too broad for this commit, in which the report, this record, the
    message, the verbatim records and the session's own evidence are the session's, and proposed a longer line.
    The session kept the standing formula and states the division in the message's body and in section 1 above.
    This is the one finding of that reading which was not applied as proposed.""")
# 23 and 24
rep("""(two Reads, 19:53:47–48), B2 (two Reads, 20:27:22), B3 (a shell command and a Read, 20:42:30), B4 (two `mkdir`,
  21:36:43–44). B1, B2 and B3 were found by the session's transcript audit and were not in the subagent's
  hand-backs; B2 and B3 came after it had logged B1; B4 it reported itself. Rule "no other top-level `cd`": one
  command began with a second `cd` into its scratch folder (21:53:13), found by the session's audit and not in its
  hand-back.""",
"""(two Reads, 19:53:47–48), B2 (two Reads, 20:27:22), B3 (a shell command and a Read, 20:42:30), B4 (two `mkdir`,
  issued 21:36:43–44 by the session's record; both directories are stamped 21:36:46). B1, B2 and B3 were found by
  the session's transcript audit and were not in the subagent's hand-backs; B2 and B3 came after it had logged B1;
  B4 it reported itself. Rule "no other top-level `cd`": B5, one command that began with a second `cd` into its
  scratch folder (21:53:13), found by the session's audit and not in its hand-back. Rule "no deletion or overwrite
  in scratch": B6, one in-place edit of its own findings file (22:33), reported by itself.""")
# 25
rep("""(faults found on its own review; second versions placed).""",
    """(faults found on its own review; second versions placed); later items — its state check's exit 1 on an extra
  check of its own, which flagged the session's verbatim record (explained, nothing at fault), a failed display
  script and a false negative of a quotation check in Phase 4 — are in the addendum.""")
# 26
rep("""- Its context was compacted by the harness after 21:44:51; it re-displayed every figure of its hand-back from the
  placed files.""",
"""- Its context was compacted by the harness after 21:44:51; before writing a figure into its hand-back it displayed
  it again — from the placed files, its scratch logs or a fresh read-only command.
- It corrected three statements of its own Hand-back 3 in its log (22:30:36): the sentence just mentioned; that the
  `rsync` of the replica and its rehearsal script's use of `sh` were "not deviations" (both depart from its first
  brief's rules and were prescribed by the Phase 3 brief and its model script); and three read-only git commands
  outside the list of its rule 4, not reported before.""")
# 27
rep("""reminder; it logged them and acted on none. The session's own headers of the kind are disclosed in the verbatim
record.""",
"""reminder; it logged them and acted on none. The harness displays of the kind shown to the session are disclosed in
the header of the verbatim record.""")
# section 5, the session: the findings of Phase 4 (mine)
rep("""- In the previous milestone: the miscounted split of decision 9.
- No command of the session was refused by the harness.""",
"""- In the previous milestone: the miscounted split of decision 9.
- Its first versions of the report, this record, the commit message and the audit README had 10 material and 23
  wording faults, found by the subagent's reading on scratch copies before anything was placed
  (`process/review_of_session_texts.txt`). The material ones: two event times taken from the wrong clock reading
  (the append; the verifier run); "the whole library" for the Codex audit of `d16bdf03`, which checked 18,350
  declarations and left its 93 `._unsafe_rec` helpers unchecked; a file cited that did not exist yet; `rfl`
  comparisons attributed to the subagent's conformance run; "both parties' checks" for a folder that holds the
  subagent's only; the commit message's division of work without the session's four edits before the append; and
  its Attribution line (decision 11). All were applied as proposed except the last.
- No command of the session was refused by the harness.""")
# 28
rep("""Checked by the session's script against the hash lists taken at 19:35 (`process/check_pre_commit_output.txt`): of the
5,850 tracked files, 5,848 are unchanged;""",
"""Checked by the session's script (`process/check_script.sh.txt`, mode `pre`) against the hash lists taken at 19:35,
in its run of 22:37:27 before the final files were placed (`process/check_before_final_placement_output.txt`): of
the 5,850 tracked files, 5,848 are unchanged;""")
rep("""unchanged. New files lie only under `TurmiteLean/Highways/Plateau/`, `scripts/plateau/`,
`docs/m2_plateau_reduction_evidence/`, and the three documents of this milestone in `docs/`.""",
"""unchanged. New files lie only under `TurmiteLean/Highways/Plateau/`, `scripts/plateau/`,
`docs/m2_plateau_reduction_evidence/`, and the three documents of this milestone in `docs/`. The same script is
run again after the final files are placed and before the staging, and once more on the commit; those results
cannot be part of the commit they check and are in the session's hand-back to the author.""")
assert ' him ' not in t and ' his ' not in t and ' he ' not in t and 'EOF_MARKER' not in t
open(SP + '/pr_final/m2_plateau_reduction_completion_record_v2.md', 'w', encoding='utf-8').write(t)
print('record v2: %d replacements; %d lines, %d bytes' % (n[0], t.count('\n'), len(t.encode())))
