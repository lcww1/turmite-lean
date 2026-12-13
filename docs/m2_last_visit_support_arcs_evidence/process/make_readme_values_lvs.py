#!/usr/bin/env python3
"""Orchestrator (lvs): write the values file of fill_readme_lvs.py (the session's texts of the evidence README).
Every time, count and digest of these texts is read here from a file and asserted: the session's message stamps
(send stamps file), the stamps of the subagent's hand-back calls (the session's last copy of its record), the
`time`/`start`/`written` lines of the session's check outputs, the file times of the eight source files, the
session's figures file as issued with Phase 4, and the session's failures list. The items for the phases after
Phase 3 come from a text file that the session writes after each phase. Text only; starts no process.
usage: python3 -I make_readme_values_lvs.py <last copy of the subagent's record> <send stamps file> <later items file> <failures list> <out (must not exist)>"""
import datetime, hashlib, json, os, re, sys
T, sends_p, later_p, fail_p, out = sys.argv[1:6]
assert not os.path.exists(out)
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'; R = SP + 'review_lvs/'
REPO = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/'
rd = lambda p: open(p, encoding='utf-8').read()
FIG = rd(SP + 'lvs_inputs_phase4/session_figures.txt')
fig1 = ' '.join(FIG.split())
def fig(s):
    assert ' '.join(s.split()) in fig1, 'not in the figures file: ' + s
    return s
def g(iso):                    # an ISO stamp (UTC) of a record, truncated to the second, as a GMT time without its date
    return iso[11:19]
def day(iso): return iso[:10]
sends = [l.split(' ')[0] for l in rd(sends_p).split('\n') if ' SendMessage ' in l or ' Agent ' in l]
hb = []
for line in open(T, encoding='utf-8'):
    try: r = json.loads(line)
    except Exception: continue
    if r.get('type') == 'assistant':
        for c in (r.get('message') or {}).get('content') or []:
            if isinstance(c, dict) and c.get('type') == 'tool_use' and c.get('name') not in ('Bash', 'Read', 'Edit', 'Write'):
                hb.append(r.get('timestamp') or '')
assert len(sends) >= 7 and len(hb) >= 6 and all(a < b for a, b in zip(sends, hb)) and all(b < a for a, b in zip(sends[1:], hb))
assert all(day(x) == '2026-12-13' for x in sends + hb)
def first(p, pat):
    m = re.search(pat, rd(R + p), re.M); assert m, (p, pat); return m.group(1)
def mt(p):                     # a file's modification time, GMT
    return datetime.datetime.fromtimestamp(os.path.getmtime(p), datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S')
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
# --- times read from the outputs
t_start = first('original_checkout_state_at_start_as_displayed.txt', r'^taken (2026-12-12 \d\d:\d\d:\d\d) GMT$')
t_after3 = first('original_checkout_state_after_phase3_output.txt', r'^taken (2026-12-13 \d\d:\d\d:\d\d) GMT$')
b1 = rd(SP + 'lvs_builds/baseline_build_1.txt'); b2 = rd(SP + 'lvs_builds/baseline_build_2_gap_three_closure.txt')
bt = lambda t: (re.search(r'^start (\S+ \S+) GMT', t, re.M).group(1), re.search(r'exit status (\d+) \| end (\S+ \S+) GMT', t).groups())
(b1s, (b1x, b1e)), (b2s, (b2x, b2e)) = bt(b1), bt(b2)
assert b1x == b2x == '0'
t_targets = mt(SP + 'lvs_inputs_open/targets_fixed_out.txt')
nd = re.search(r'^START (.*) GMT$', rd(R + 'nanoda_run_dev.txt'), re.M).group(1), re.search(r'^END (.*) GMT$', rd(R + 'nanoda_run_dev.txt'), re.M).group(1)
nr = re.search(r'^START (.*) GMT$', rd(R + 'nanoda_run_record.txt'), re.M).group(1), re.search(r'^END (.*) GMT$', rd(R + 'nanoda_run_record.txt'), re.M).group(1)
c1, c2 = mt(R + 'conform_orch_draft1_out.txt'), mt(R + 'conform_orch_final_out.txt')
assert sha(R + 'conform_orch_draft1_out.txt') == sha(R + 'conform_orch_final_out.txt')
assert rd(R + 'conform_orch_draft1_err.txt') == '' and rd(R + 'conform_orch_final_err.txt') == ''
t_snap = first('snapshot_vs_worktree_output.txt', r'^time (\S+ \S+) GMT')
t_dvm, t_ctl, t_sig = mt(R + 'driver_vs_model_output.txt'), mt(R + 'controls_table_output.txt'), mt(R + 'signatures_vs_targets_output.txt')
t_rowd = first('rows_vs_inventory_dev_output.txt', r'^written (\S+ \S+) GMT'); t_rowr = first('rows_vs_inventory_record_output.txt', r'^written (\S+ \S+) GMT')
t_bp = first('baseline_paths_check_output.txt', r'^time (\S+ \S+) GMT')
t_frozen = mt(R + 'frozen_eight.sha256')
ck = rd(R + 'make_checkout_output.txt'); ck_s = re.search(r'^start (\S+ \S+) GMT', ck, re.M).group(1); ck_e = mt(R + 'make_checkout_output.txt')
t_help = first('reproved_helpers_compare_output.txt', r'^time (\S+ \S+) GMT')
t_id = first('outputs_identity_check_output.txt', r'^time (\S+ \S+) GMT'); t_kinds = first('verifier_output_diff_kinds_output.txt', r'^written (\S+ \S+) GMT')
t_w1 = first('record_run_writes_checkout_output.txt', r'^written (\S+ \S+) GMT'); t_w2 = first('record_run_writes_repository_output.txt', r'^written (\S+ \S+) GMT')
tb = R + 'tracked_baseline_check_after_phase3.txt'; tbl = rd(tb).split('\n'); tbl = [l for l in tbl if l]
assert len(tbl) == 12380 and all(l.endswith(': OK') for l in tbl)
t_tb = mt(tb)
EIGHT = ['docs/m2_last_visit_support_arcs_instruction_verbatim.md', 'TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean',
         'TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean', 'scripts/plateau_last_visit_support_arcs/KernelAudit.lean',
         'scripts/plateau_last_visit_support_arcs/TheoremStatements.lean', 'scripts/plateau_last_visit_support_arcs/check_outputs.py',
         'scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt',
         'scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh']
frozen = dict((l.split('  ')[1], l.split('  ')[0]) for l in rd(R + 'frozen_eight.sha256').split('\n') if l)
assert sorted(frozen) == sorted(EIGHT) and all(sha(REPO + f) == frozen[f] for f in EIGHT)
ft = {f: mt(REPO + f) for f in EIGHT}
assert all(ft[f] < t_frozen for f in EIGHT)
nums = [int(x) for x in re.findall(r'^ ?(\d+)\. 2026-12-1[23]', rd(fail_p), re.M)]
assert nums == list(range(1, len(nums) + 1)), nums
nfail = len(nums)
ctl = rd(R + 'controls_table_output.txt')
V = {}
V['TIMES_SENTENCE'] = 'The commission arrived on 2026-12-12 at 23:47:24 GMT (the stamp of the message in the session\'s record); every clock\ntime in this file is GMT, and a stamp of a record is given truncated to the second.'
fig('one pasted text with no typed words'); fig('2026-12-12 at 23:47:24 GMT')
V['SOURCE_TIMES'] = ('The table is made from the files as they stood when this README was filled. By file time the record was written on\n'
  '%s, `LastVisit.lean` last on %s, `SupportArcs.lean` last on %s (the documentation correction of Phase 2), the driver\'s\n'
  '`KernelAudit.lean` and `check_outputs.py` on %s, its expected statements on %s, and its `TheoremStatements.lean` and\n'
  'shell driver last on %s (the corrected description comments, Phase 2d). The session recorded the eight digests on\n'
  '%s (`orchestrator_checks/frozen_eight.sha256`) and checked the files against that list at its later state checks;\n'
  'the last such check before the staging is `orchestrator_checks/frozen_eight_check_before_staging.txt`.' % (
      ft[EIGHT[0]], ft[EIGHT[1]], ft[EIGHT[2]], ft[EIGHT[3]], ft[EIGHT[6]], ft[EIGHT[4]], t_frozen))
assert ft[EIGHT[3]] == ft[EIGHT[5]] and ft[EIGHT[4]] == ft[EIGHT[7]]
S = []
S.append('1. **Read-only verification before anything else (the session; %s).** The two accepted commits and their sole\n   parents, the tracked worktree and index of the original checkout, the toolchain pin, and the private baseline\n   by the content-list method (the archived list verified first, then exactly its listed files re-hashed):\n   `orchestrator_checks/original_checkout_state_at_start_output.txt`. The same script ran again after the runs of\n   record (%s, `original_checkout_state_after_phase3_output.txt`) and before the commit\n   (`original_checkout_state_before_commit_output.txt`); the script is `original_checkout_state_lvs.py`. Each of\n   these three files is the script\'s displayed result without two fields of its last line (see each file\'s first\n   line); the lists that the script writes hold file names and stay outside the repository.' % (t_start, t_after3))
S.append('2. **The isolated worktree (the session; ONE command, 2026-12-12 23:51:36).** A linked worktree on the new branch\n   `lean/m2-last-visit-two-support-arcs-2026-12-12` at a3d09ee7, in a fresh directory under the prefix that the\n   commission authorises. The command added the branch ref and the worktree\'s registration to the repository\'s\n   shared git directory. The worktree had no build products: the session built the unchanged baseline in it\n   (`orchestrator_checks/baseline_build_1.txt`, `lake build`, %s to %s, exit %s;\n   `baseline_build_2_gap_three_closure.txt`, the accepted north-edge module with its imports, %s to %s, exit %s) and\n   took the lists of its 12,380 tracked files and of the earlier archive directories with their digests (2026-12-12\n   23:54:30 to 23:54:50; the lists stay outside the repository, the results of the re-hashes against them are\n   `orchestrator_checks/tracked_baseline_check_summary.txt`).' % (b1s, b1e[11:], b1x, b2s, b2e[11:], b2x))
fig('Created by the session with ONE command on 2026-12-12 at 23:51:36 GMT'); fig('23:54:30 to 23:54:50 GMT'); fig('12,380 tracked files with their sha256')
S.append('3. **The statements fixed before the first brief (the session; %s).** Six propositions as `#check` lines, elaborated\n   by the pinned Lean against the baseline library, exit 0: `orchestrator_checks/targets_fixed.lean.txt` and Lean\'s\n   print `targets_fixed_out.txt`. Nothing is proved or defined there.' % t_targets)
fig('elaborated against the baseline library on 2026-12-12 at 23:55:54 GMT (exit 0, empty standard error)'); assert t_targets == '2026-12-12 23:55:54'
S.append('4. **The commission recorded verbatim (the session; file time %s).** Cut from the session\'s record by script and\n   placed with a header (`process/extract_commission_lvs.py`, `process/make_verbatim_header_lvs_v2.py`,\n   `process/verbatim_header_template_v2.md`).' % ft[EIGHT[0]])
S.append('5. **Phase 1: the two modules (the subagent; launched 2026-12-13 %s, hand-back %s).** Brief:\n   `process/briefs/brief_phase1.md`; hand-back: `process/subagent_handback_phase1.txt`; the subagent\'s files of the\n   phase are under `subagent/`.' % (g(sends[0]), g(hb[0])))
S.append('6. **The session\'s checks of the first hand-back (2026-12-13).** Its exporter and nanoda chain, development run\n   (%s to %s; `nanoda/`); its conformance file, written from the fixed targets before the hand-back, compiled by the\n   pinned Lean (output written %s, exit 0, empty standard error: `orchestrator_checks/conform_orch.lean.txt`,\n   `conform_orch_out_on_first_handback_bytes.txt`; generator `make_conform_orch_lvs.py`); Lean\'s print of the four\n   fixed propositions for the later comparison (`targets_printed.lean.txt`, `targets_printed_out.txt`).' % (nd[0][11:], nd[1][11:], c1[11:]))
S.append('7. **Phase 2: the focused driver, its controls and a documentation correction in `SupportArcs.lean` (the subagent;\n   message %s, hand-back %s).** Brief: `process/briefs/brief_phase2.md`; hand-back:\n   `process/subagent_handback_phase2.txt`.' % (g(sends[1]), g(hb[1])))
S.append('8. **The session\'s checks of the second hand-back (2026-12-13).** Its exporter and nanoda chain, THE RUN OF RECORD\n   (%s to %s; `nanoda/`); the driver against its model after undoing the renames (%s,\n   `orchestrator_checks/driver_vs_model_output.txt`); the subagent\'s controls tabulated against the outcomes the\n   brief had fixed (%s, `controls_table_output.txt`; the script\'s first version parsed no row:\n   `controls_table_output_first_version_no_row_parsed.txt`); the driver\'s expected statements against Lean\'s print\n   of the fixed propositions (%s, `signatures_vs_targets_output.txt`); the rows of the driver\'s declarations table\n   against the session\'s inventory (%s, `rows_vs_inventory_output_development.txt`); the 49 baseline outputs and\n   `verify_parity_output.txt` present as blobs of a3d09ee7 and as files (%s, `baseline_paths_check_output.txt`).' % (
      nr[0][11:], nr[1][11:], t_dvm[11:], t_ctl[11:], t_sig[11:], t_rowd[11:], t_bp[11:]))
S.append('9. **Phases 2b, 2c and 2d: two descriptive comments of the driver corrected (the subagent, on wordings of the\n   session; messages %s, %s and %s; hand-backs %s, %s and %s).** The wording that the Phase 2 brief had prescribed\n   for those comments was wrong about D; the session\'s first two corrected wordings were stopped by the subagent\'s\n   reading before any edit, and the third was applied (`process/briefs/phase2b/`, `phase2c/`, `phase2d/`;\n   `process/subagent_handback_phase2b.txt`, `2c`, `2d`). The eight files were then frozen (the list of digests is of\n   %s).' % (g(sends[2]), g(sends[3]), g(sends[4]), g(hb[2]), g(hb[3]), g(hb[4]), t_frozen))
fig('the wording that the Phase 2 brief prescribed was wrong about D'); fig('its first two corrected wordings were stopped by the subagent\'s adversarial readings before any edit')
S.append('10. **The session\'s checks on the frozen files (2026-12-13).** The conformance file compiled again (output written\n   %s, exit 0, empty standard error; the output has the sha256 of the first: `conform_orch_out.txt`); the\n   disposable checkout for run 1 made by one script run (%s to %s: `make_checkout_lvs.sh.txt`,\n   `make_checkout_output.txt`); the two helpers that `SupportArcs.lean` proves again compared line by line with\n   the baseline\'s (%s, `reproved_helpers_compare_output.txt`).' % (c2[11:], ck_s[11:], ck_e[11:], t_help[11:]))
S.append('11. **Phase 3: the runs of record (the subagent; message %s, hand-back %s).** Ten commands, each started once, one\n   after the other, in the order of the table; brief: `process/briefs/brief_phase3.md`; hand-back:\n   `process/subagent_handback_phase3.txt`. Times in the table are of 2026-12-13, read from each run\'s own `date -u`\n   lines.' % (g(sends[5]), g(hb[5])))
V['STEPS'] = '\n'.join(S)
m = re.search(r'window (2026-12-13 \d\d:\d\d:\d\d) to (2026-12-13 \d\d:\d\d:\d\d) GMT', rd(R + 'record_run_writes_repository_output.txt'))
A = []
A.append('12. **The session\'s checks after the runs (2026-12-13).** The 49 standard outputs against the blobs of a3d09ee7\n   under `docs/m2_north_edge_history_shortest_gap_evidence/`, the programs that ran against their blobs, and the\n   new driver\'s five outputs against its last development run (%s, `orchestrator_checks/outputs_identity_check_output.txt`);\n   what differs between the captured output of run 1 and the previous `verify_parity_output.txt`, which the\n   commission leaves out of the fourteen (%s, `verifier_output_diff_kinds_output.txt`); the new driver\'s\n   declarations table against the session\'s inventory (%s, `rows_vs_inventory_output_record.txt`); the ten\n   commands as the subagent submitted them (`runs_of_record_commands_output.txt`); what was written during run 1\n   in the checkout and during Phase 3 in the worktree, by modification time (%s,\n   `record_run_writes_check_output_run1_checkout.txt`, `record_run_writes_check_output_phase3_worktree.txt`); the\n   re-hash of the 12,380 tracked files of the worktree (ended %s: 12,380 lines, each ending in `: OK`); the\n   original checkout (item 1).' % (t_id[11:], t_kinds[11:], t_rowr[11:], t_w1[11:], t_tb[11:]))
later = rd(later_p).strip('\n')
V['AFTER_RUNS'] = '\n'.join(A) + ('\n' + later if later else '')
V['SUBAGENT_PARTS'] = ''
V['LIMITS'] = '\n'.join([
 '- **Compiled by the pinned Lean.** The two modules, with every private helper and generated auxiliary, were compiled\n  without error in the subagent\'s builds of the final bytes, in run 9 and in the session\'s isolated snapshot (by the\n  subagent\'s failures list an earlier development compile of a scratch copy of `LastVisit.lean` had failed). That is\n  the kernel check of the four theorems as stated. It says nothing about whether their hypotheses hold anywhere.',
 '- **The focused driver** (`focused/`) audits the two modules\' declarations by kernel identity, kind and defining\n  module, their axiom dependencies and the four printed statements, with the rules of the accepted north-edge\n  driver. A limit that one of the subagent\'s added controls shows: the checker\'s rule W9 accepts a PUBLIC generated\n  constant under a target; the two modules have none (the inventories).',
 '- **nanoda** (`nanoda/`): a checker independent of Lean\'s kernel in implementation, run by the session, which also\n  fixed the statements and directed the work; it is not independent of the session, of Lean\'s elaborator or of the\n  exporter, and it covers the 33 new constants with their dependency closure and nothing else.',
 '- **The conformance files** show that the commission\'s statements and its two contract propositions follow from the\n  four theorems and the accepted library, as Lean examples in files outside the library. They add no declaration to the library\n  (the subagent\'s file declares abbreviations of its own, for its examples only).',
 '- **The 49 inherited outputs** are byte-identical to the accepted ones: the accepted verifier and the seven inherited\n  focused drivers, unchanged, reproduce their outputs with the new files present: the verifier in the session\'s\n  disposable checkout, the seven drivers run from the worktree into scratch destinations. This shows nothing\n  about the new theorems. The captured output of run 1 is NOT identical to the previous one; by the session\'s\n  comparison the difference is in Lake\'s progress lines and in the position of 18 other lines.',
 '- **The checks of the original checkout** are read-only git queries and content hashing by the session. They show\n  that HEAD, the branch, the index and the tracked files were as before at the three times named, and that the files\n  of the archived private list had their listed content. Additional untracked files are another party\'s work in\n  progress; they are counted and nothing more.',
 '- **The script audits of the subagent\'s record** read the tool inputs as submitted. They show which commands were\n  submitted and when; they cannot show what a command did beyond its text.',
 '- **Durations** say nothing about the proofs: another party\'s builds shared the machine.'])
fig('56 rows, 56 distinct names'); fig("the checker's rule W9 accepts a PUBLIC generated constant under a target; the two modules have none")
fig('18 such lines on each side stand at another position'); fig('3,638 declarations')
V['FAILURE_COUNT'] = str(nfail)
V['NOT_HERE'] = '\n'.join([
 '- The export, the mutated exports and the fixtures of the nanoda check (their digests are in `nanoda/manifests/`), the\n  snapshot and every compiled object.',
 '- The disposable checkout in which run 1 ran (a clone of the worktree\'s branch with a copy of its build directory).',
 '- The full listings of the re-hashes of the 12,380 tracked files (one line per file; a summary of each is here).',
 '- The archived private list, the lists that the checks of the original checkout write, and every file that names an\n  untracked file of the original checkout.',
 '- The session\'s copy of the subagent\'s record (the audits made from it by script are in `process/`).',
 '- The comparison of the commit\'s tree with its parent\'s, which can only be made after the commit.'])
open(out, 'w', encoding='utf-8').write(''.join('@@%s@@\n%s\n' % (k, v) for k, v in V.items()))
print('values written: %d keys | failures counted %d | sends %d | hand-back calls %d | later items: %d lines' % (len(V), nfail, len(sends), len(hb), later.count('\n') + (1 if later else 0)))
