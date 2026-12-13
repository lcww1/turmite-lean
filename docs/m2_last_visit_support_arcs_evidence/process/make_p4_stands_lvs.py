#!/usr/bin/env python3
"""Orchestrator (lvs): compose section 1 of the Phase 4 brief ("what stands after Phase 3"). Every figure is taken NOW:
from my audit tools run on the copy of the subagent's record after hand-back 3 (read-only subprocesses), from
read-only git queries of the worktree and from my captured check outputs. Writes one file (refuses to overwrite).
usage: python3 -I make_p4_stands_lvs.py"""
import hashlib, os, re, subprocess, sys, time
SP = '/private/tmp/claude-501/s/287161708042/scratchpad'; R = SP + '/review_lvs'
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
out = R + '/p4_stands.md'; assert not os.path.exists(out)
run = lambda *a: subprocess.run(list(a), capture_output=True, text=True, check=True).stdout
rd = lambda n: open(R + '/' + n, encoding='utf-8').read()
T = R + '/agent_transcript_P3.jsonl'; S = '2026-12-13T01:29:40Z'
a = run('python3', '-I', R + '/audit_phase.py', T, S)
calls = re.search(r'tool calls since [\d:]+Z?: (\d+) (\{.*\})', a); n_calls = calls.group(1); kinds = eval(calls.group(2))
bash, nocd, cd2 = re.search(r'Bash: (\d+) \| without the leading cd: (\d+) \| with another cd: (\d+)', a).groups()
assert re.search(r'\| network: 0 \| git mutations: 0 \| rm: 0 \|', a)
m = run('python3', '-I', R + '/multi_call_messages.py', T, S); multi = re.search(r'with more than one: (\d+)', m).group(1)
mrows = re.findall(r'^   (\d\d:\d\d:\d\d)  2 x Read', m, re.M); assert len(mrows) == int(multi) == 2
rp = run('python3', '-I', R + '/relative_paths.py', T, S); rel, relw = re.search(r'naming a repository path in relative form: (\d+) \| of them writing to such a path: (\d+)', rp).groups()
er = run('python3', '-I', R + '/error_results_lvs.py', T, S)
n_err = len(re.findall(r'^--- error-flagged result \d+:', er, re.M)); n_nf = len(re.findall(r'^File does not exist', er, re.M)); assert (n_err, n_nf) == (158, 157)
oc = run('python3', '-I', R + '/original_checkout_touches_lvs.py', T, S)
touch = [int(re.search(k + r':\s+(\d+)', oc).group(1)) for k in ('original checkout', 'Turmites', 'vant-hunts')]
cm = run('python3', '-I', R + '/subagent_compaction_marks_lvs.py', T); marks = re.search(r'compaction marks: (\d+)', cm).group(1); hb = re.search(r'hand-back calls: (\d+)', cm).group(1)
mark = re.search(r'^   (\S+)  COMPACTION MARK', cm, re.M).group(1)
g = lambda *x: run('git', '--no-optional-locks', '-C', WT, *x)
t_state = time.strftime('%H:%M:%S', time.gmtime())
head, branch = g('rev-parse', 'HEAD').strip(), g('branch', '--show-current').strip()
st = [l for l in g('status', '--porcelain').split('\n') if l]; st_all = [l for l in g('status', '--porcelain', '--untracked-files=all').split('\n') if l]
staged = [l for l in g('diff', '--cached', '--name-only').split('\n') if l]; mod = [l for l in g('diff', '--name-only').split('\n') if l]
assert head == 'a3d09ee7552b9c49e2bb9e47fb9b5db48547c471' and len(st) == 3 and len(st_all) == 8 and not staged and not mod
frozen = [l.rstrip('\n').split('  ', 1) for l in open(R + '/frozen_eight.sha256', encoding='utf-8')]
for h, p in frozen: assert hashlib.sha256(open(WT + '/' + p, 'rb').read()).hexdigest() == h, p
o = rd('outputs_identity_check_output.txt'); t_cmp = re.search(r'^time 2026-12-13 (\d\d:\d\d:\d\d) GMT$', o, re.M).group(1)
assert 'as blobs of a3d09ee7: 14 of 14 | as in the working tree: 14 of 14' in o and len(re.findall(r'as blobs of a3d09ee7: 5 of 5 \| as in the working tree: 5 of 5', o)) == 7
assert len(re.findall(r'\| development run: identical$', o, re.M)) == 5
hb3 = rd('subagent_handback_P3.txt'); mine = re.findall(r'([0-9a-f]{64})\s+(\d+) bytes  mode 644  (\S+)', o)
assert len(mine) == 54 and all(h in hb3 for h, b, n in mine)
v = rd('verifier_output_diff_kinds_output.txt'); t_v = re.search(r'^written 2026-12-13 (\d\d:\d\d:\d\d) GMT$', v, re.M).group(1)
assert "only in this run, by kind: {'Built': 93, 'Replayed': 8, 'not a progress line': 18}" in v and "only in the previous run, by kind: {'Replayed': 16, 'not a progress line': 18}" in v
tb = open(R + '/tracked_baseline_check_after_phase3.txt', encoding='utf-8').read().split('\n')[:-1]; assert len(tb) == 12380 and all(l.endswith(': OK') for l in tb)
ocs = rd('original_checkout_state_after_phase3_output.txt'); t_oc = re.search(r'^taken 2026-12-13 (\d\d:\d\d:\d\d) GMT$', ocs, re.M).group(1)
assert 're-hash of exactly the listed files: 1514 listed, 1514 with the listed content, 0 missing' in ocs and 'staged paths: 0 | tracked paths differing from the index: 0' in ocs
fl = rd('my_failures.txt'); n_fail = len(re.findall(r'^ ?\d+\. 2026-12-1[23]', fl, re.M)); assert n_fail == 25
stands = f"""Hand-back 3 is received (`PHASE 3 COMPLETE`). All times 2026-12-13 GMT.

- My script audits of a copy of your record, for the calls after my Phase 3 message: {n_calls} tool calls ({kinds['Bash']} commands,
  {kinds['Read']} Read calls, {kinds['Edit']} Edit, {kinds['Write']} Write, the hand-back); {multi} messages with more than one tool call (two Read calls
  each, {mrows[0]} and {mrows[1]}), as you report; {nocd} commands without the leading `cd`, {cd2} with a second `cd`; no git
  mutation, no network command; {rel} commands naming a repository path in relative form, {relw} of them writing to
  one (the count equals the nine prescribed commands: run 1's destination and the script path of runs 2 to 9; the
  two log texts you report in addition are not flagged by my script — keep your own count); {touch[0]} calls naming
  the original checkout, {touch[2]} naming vant-hunts, {touch[1]} naming Turmites (an Edit of your own `conduct.txt`, the word in its
  text). Error-flagged results: {n_err} — the refused Edit you report and {n_nf} Read calls of an exit file that did not
  exist yet. You write that you did not count the latter; the count is mine and goes into the report as mine (item
  H). My brief forbade Bash commands between a launch and its notice, not Read calls: it is not a breach.
- Compaction: my copy holds {marks} compaction mark, stamped {mark[11:19]}, inside run 1, as you report. For Phase 2
  you reported a harness note and my copy holds no mark there: item H gives both statements; the report states
  each under its party and reconciles nothing.
- State at {t_state}: HEAD `{head}` on `{branch}`; {len(st)} status
  lines ({len(st_all)} with every untracked file listed); {len(staged)} staged; {len(mod)} tracked files modified; the eight frozen files (the
  record and the seven sources) have their frozen digests.
- My own comparison of the outputs ({t_cmp}; item F1): the fourteen and the seven times five are identical to their
  blobs at a3d09ee7 and to the working-tree files; the new driver's five equal those of development run 2. Every
  one of the {len(mine)} digests in my comparison occurs in your hand-back: your figures and mine agree.
- The captured output of run 1 against the previous one ({t_v}; item F2): my classification agrees with yours —
  only Lake's progress lines differ (93 `Built`, 8 `Replayed` and 18 moved lines only in this run; 16 `Replayed` and
  the same 18 only in the previous one).
- Preservation: my re-hash of all 12,380 tracked files found every one unchanged (item G); my read-only check of
  the original checkout at {t_oc} found its index, its tracked files and the private baseline unchanged (item G2).
- My failures list has {n_fail} items now (`P4/my_failures.txt`)."""
assert '{' not in stands and 'TODO' not in stands
open(out, 'w', encoding='utf-8').write(stands + '\n'); print(stands)
