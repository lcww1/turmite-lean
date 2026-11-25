#!/usr/bin/env python3
"""Orchestrator: apply the subagent's Phase 4 findings 1-14 to the report (v1 -> v2). Every old text must occur once."""
import sys
SP = sys.argv[1]
t = open(SP + '/pr_final/m2_plateau_reduction_report_v1.md', encoding='utf-8').read()
n = [0]
def rep(old, new):
    global t
    assert t.count(old) == 1, (old[:70], t.count(old))
    t = t.replace(old, new); n[0] += 1
# 1
rep("""Process, parties, failures and reruns: `docs/m2_plateau_reduction_completion_record.md`. The Lean modules, the
verifier stage and the evidence tables are the subagent's (Claude Opus 5.5), proved to statements that the
orchestrating session (Claude Fable 5.2) fixed before the work; this report was written by the orchestrating session
and checked by the subagent.""",
"""Process, parties, failures and reruns: `docs/m2_plateau_reduction_completion_record.md`. The Lean modules (proved to
statements that the orchestrating session, Claude Fable 5.2, fixed before the work), the verifier stage, the verifier
run of record and the theorem correspondence table are the subagent's (Claude Opus 5.5); this report was written by
the orchestrating session and checked by the subagent.""")
# 2
rep("""   proved). Every pair of returns with one stored visited set lies in one such run, with `T j − T i ≤ zeroGap m`; the
   corollary for distinct odd returns satisfying `BlankReturnDataEq` is conditional only.""",
"""   proved). Every two returns `i < j` with one stored visited set lie in one such run, that of `m = A(T i)`, with
   `T j − T i ≤ zeroGap m`; the corollary for distinct odd returns satisfying `BlankReturnDataEq` is conditional only.""")
# 3
rep("""   first-hit bound includes `n = 0`. The run of a rank is empty exactly when ranks `m` and `m+1` are discovered in
   one tour (then no positive return has area `m`), a single return when `a_m = b_m` (zero duration), a proper
   interval when `a_m < b_m` (positive gap).""",
"""   first-hit bound includes `n = 0`. For a rank `m ≥ 1`, the run is empty exactly when ranks `m` and `m+1` are
   discovered in one tour (then no positive return has area `m`), a single return when `a_m = b_m` (zero duration), a
   proper interval when `a_m < b_m` (positive gap).""")
# 4
rep("""affected sentence with its line number (30 tagged quotations; `correction/` holds every version, both parties'
checks and the append record).""",
"""affected sentence with its line number (30 tagged quotations). `correction/` holds every version, the subagent's
quotation checks and the append record; the session's own quotation checks are in `orchestrator_checks/`.""")
# 5 and 6
rep("""`VisitedBridge`) — the reason the hypothesis is there. No Lean statement of this milestone concerns `i = 0`. The length of
  `footprint m` is `m` only for `m ≥ 1`; the endpoint identities, `footprint_nodup`, `mem_footprint` and
  `zeroGap_eq_zero_iff` hold for every `m`.""",
"""`VisitedBridge`) — the reason the hypothesis is there. No Lean statement of this milestone states these facts about
  return 0: the statements that need a positive return carry `0 < i`, and `equal_visited_same_plateau` derives it.
  The length of `footprint m` is `m` for `m ≥ 1` (`footprint_length`); on paper `footprint 0` is the origin alone, of
  length 1. The endpoint identities, `zeroGap_eq`, `footprint_nodup`, `mem_footprint` and `zeroGap_eq_zero_iff` hold
  for every `m`.""")
rep("""- **Limits.** The remark on return 0 in 2.2 and the logarithmic reading in 2.4 are paper statements, not Lean
  statements.""",
"""- **Limits.** The remarks on return 0 and on `footprint 0` in 2.2 and the logarithmic reading in 2.4 are paper
  statements, not Lean statements.""")
# 7
rep("""  `empty_iff_same_tour`: `lastReturn m < firstReturn m` exactly when `tour (H4 (m+1)) = tour (H4 m)` — both
  discoveries in one tour.""",
"""  `empty_iff_same_tour` (`m ≥ 1`, as for every case lemma below): `lastReturn m < firstReturn m` exactly when
  `tour (H4 (m+1)) = tour (H4 m)` — both discoveries in one tour.""")
# 8
rep("""- **Repository verifier** (`scripts/verify_parity.sh`; one run, the run of record, `verify_parity_output.txt`,
  21:16:56–21:20:52 GMT): PASS.""",
"""- **Repository verifier** (`scripts/verify_parity.sh`; one run, the run of record, `verify_parity_output.txt`,
  21:16:57–21:20:09 GMT by the stamps of its output file; the subagent's clock readings around the run are 21:16:44
  and 21:20:52): PASS.""")
# 9
rep("""The verifier edit is additive (45 lines added, 3 lines replaced by extended ones); it protects 75
  archive directories, the previous milestone's evidence now among them.""",
"""The verifier edit is additive (numstat 45 3: three lines replaced by four extended ones, and 41 new
  lines); it protects 75 archive directories, the previous milestone's evidence now among them.""")
# 10 and 11
rep("""  subagent's run (`phase2/conform_out.txt`) and in the session's own (`orchestrator_checks/conform_orch_out.txt`);
  the seven definitions equal the fixed text. The session read the three modules in full: no hypothesis beyond
  those of the fixed statements, and no evaluation of the walk beyond its initial state and rank zero.""",
"""  subagent's run (`phase2/conform_out.txt`, which also compares the printed types with the session's fixed output)
  and in the session's own (`orchestrator_checks/conform_orch_out.txt`), which also shows by `rfl` that the seven
  definitions equal the fixed text. The session read the three modules in full: no hypothesis beyond those of the
  fixed statements, and no evaluation of the walk beyond its initial state and rank zero. The subagent's scan
  (`phase2/scan.txt`) lists every `decide`, `rfl`, `simp` and `omega` of the modules with its line and what it
  proves; those at a numeral index are the initial state, rank zero or the first hit of rank one.""")
# 12 and 13
rep("""- **Inherited, not reproduced here.** The Codex nanoda audit of `d16bdf03` (the whole library); the previous
  milestone's focused audit of the growth-clock modules; and the independent Codex review of that integration,
  which this milestone knows only through the author's statement in the commission. None of them covers the
  declarations of this milestone. Neither Claude party took part in either Codex audit or reproduced its proof
  checks.""",
"""- **Inherited, not reproduced here.** The Codex nanoda audit of `d16bdf03` (18,350 declarations of the library and
  their dependencies; its 93 compiler-generated `._unsafe_rec` partial helpers were not checked,
  `docs/m6_nanoda_audit_record.md`); the previous milestone's focused audit of the growth-clock modules; and the
  independent Codex review of that integration, which this milestone knows only through the author's statement in
  the commission. None of them covers the declarations of this milestone. Neither Claude party took part in the
  Codex audit of `d16bdf03` or in the Codex review of the integration, or reproduced their proof checks.""")
# 14
rep("""  declarations into 417 new, "805" library and "2,544" core constants; the split is 417, 806 and 2,543 (one
  private library constant was counted with the core). The total and every check are unaffected; the committed
  file is not changed (`nanoda/README.md`, last section but one).""",
"""  declarations into 417 new, "805" library and "2,544" core constants (lines 14-15, repeated in line 47); the split
  is 417, 806 and 2,543 (one private library constant,
  `_private.TurmiteLean.Parity.FiniteSupport.0.TurmiteLean.Parity.dedup.match_1.splitter`, was counted with the
  core). The total and every check are unaffected; the committed file is not changed (`nanoda/README.md`, last
  section but one).""")
# my own addition: where the preservation figures come from (the last run before the final files were placed)
rep("""- **Preservation.** Against the hash lists taken before any work: of the 5,850 tracked files, 5,848 are unchanged""",
    """- **Preservation.** Against the hash lists taken before any work (the session's script, its run of 22:37:27 GMT,
  `process/check_before_final_placement_output.txt`): of the 5,850 tracked files, 5,848 are unchanged""")
open(SP + '/pr_final/m2_plateau_reduction_report_v2.md', 'w', encoding='utf-8').write(t)
print('report v2: %d replacements; %d lines, %d bytes, max line %d' % (n[0], t.count('\n'), len(t.encode()), max(len(l) for l in t.split('\n'))))
