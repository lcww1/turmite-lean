#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): compose section 1 of the Phase 3 brief ("what stands") and the
values file of its generator. Every figure is taken NOW by this script: from my audit tools run on the copy of the
subagent's record (subprocesses, read-only), from read-only git queries of the worktree, from the files themselves
and from my captured outputs. Writes two files in review_lvs (refuses to overwrite) and prints both.
usage: python3 -I make_p3_stands_lvs.py"""
import hashlib, json, os, re, subprocess, sys, time
SP = '/private/tmp/claude-501/s/287161708042/scratchpad'; R = SP + '/review_lvs'
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
out_s, out_v = R + '/p3_stands.md', R + '/p3_values.txt'
assert not os.path.exists(out_s) and not os.path.exists(out_v)
run = lambda *a: subprocess.run(list(a), capture_output=True, text=True, check=True).stdout
now = lambda: time.strftime('%Y-%m-%d %H:%M:%S GMT', time.gmtime())
c = lambda n: format(int(n), ',')
T = R + '/agent_transcript_P2d.jsonl'; S = '2026-12-13T01:15:40Z'
a = run('python3', '-I', R + '/audit_phase.py', T, S)
calls = re.search(r'tool calls since [\d:]+Z: (\d+)', a).group(1)
bash, nocd, cd2 = re.search(r'Bash: (\d+) \| without the leading cd: (\d+) \| with another cd: (\d+)', a).groups()
m = run('python3', '-I', R + '/multi_call_messages.py', T, S); multi = re.search(r'with more than one: (\d+)', m).group(1)
rp = run('python3', '-I', R + '/relative_paths.py', T, S); rel = re.search(r'naming a repository path in relative form: (\d+)', rp).group(1)
er = run('python3', '-I', R + '/error_results_lvs.py', T, S, '100'); err = re.search(r'error-flagged results since \S+: (\d+)', er).group(1)
oc = run('python3', '-I', R + '/original_checkout_touches_lvs.py', T, S)
touch = [int(re.search(k + r':\s+(\d+)', oc).group(1)) for k in ('original checkout', 'Turmites', 'vant-hunts')]
cm = run('python3', '-I', R + '/subagent_compaction_marks_lvs.py', T); marks = re.search(r'compaction marks: (\d+)', cm).group(1); hb = re.search(r'hand-back calls: (\d+)', cm).group(1)
g = lambda *x: run('git', '--no-optional-locks', '-C', WT, *x)
t_state = now()
head, branch = g('rev-parse', 'HEAD').strip(), g('branch', '--show-current').strip()
st = [l for l in g('status', '--porcelain').split('\n') if l]; st_all = [l for l in g('status', '--porcelain', '--untracked-files=all').split('\n') if l]
staged = [l for l in g('diff', '--cached', '--name-only').split('\n') if l]; mod = [l for l in g('diff', '--name-only').split('\n') if l]
assert head == 'a3d09ee7552b9c49e2bb9e47fb9b5db48547c471' and len(st) == 3 and len(st_all) == 8 and not staged and not mod
frozen = [l.rstrip('\n').split('  ', 1) for l in open(R + '/frozen_eight.sha256', encoding='utf-8')]
rows = []
for h, p in frozen:
    b = open(WT + '/' + p, 'rb').read(); assert hashlib.sha256(b).hexdigest() == h, p
    rows.append('  - `%s`: %s lines, %s bytes, sha256 `%s`' % (p, c(b.count(b'\n')), c(len(b)), h))
nr = open(R + '/nanoda_run_record.txt', encoding='utf-8').read()
n_start, n_end = re.search(r'^START (.*)$', nr, re.M).group(1), re.search(r'^END (.*)$', nr, re.M).group(1)
n_checked = re.search(r'nanoda stdout: Checked (\d+) declarations with no errors', nr).group(1)
assert not re.search(r'^FAILED', nr, re.M) and len(re.findall(r'control-mutated-\S+ exit 101', nr)) == 4
n_inv = re.search(r'constants defined by the new modules: (\d+) \| safe (\d+) \(private (\d+)\)', nr).groups()
sv = open(R + '/snapshot_vs_worktree_output.txt', encoding='utf-8').read()
sv_t = re.search(r'^time (.*? GMT)', sv).group(1); sv_n = re.search(r'snapshot manifest lines: (\d+) \| snapshot files with the manifest digest: (\d+) \| equal to the worktree file now: (\d+)', sv).groups()
assert len(set(sv_n)) == 1
ic = open(R + '/inventory_compare_output_record.txt', encoding='utf-8').read()
ic_n = re.search(r'session chain: (\d+) kernel names \| subagent inventory: (\d+) CONSTANT blocks', ic).groups(); assert 'same set of kernel names: True' in ic
sg = open(R + '/signatures_vs_targets_output.txt', encoding='utf-8').read(); sg_n = len(re.findall(r'equals my printed target after the stated normalisation: True', sg)); assert sg_n == 4
exp_now = hashlib.sha256(open(WT + '/scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt', 'rb').read()).hexdigest()
assert ('sha256 ' + exp_now) in sg
rv = open(R + '/rows_vs_inventory_dev_output.txt', encoding='utf-8').read(); rv_bad = re.search(r'differing rows (\d+)', rv).group(1); assert rv_bad == '0'
d1, d2 = SP + '/lvs/dev_evidence_1', SP + '/lvs/dev_evidence_2'
same = sum(open(d1 + '/' + n, 'rb').read() == open(d2 + '/' + n, 'rb').read() for n in os.listdir(d1)); assert same == 5 == len(os.listdir(d2))
co = open(R + '/conform_orch_final_out.txt', 'rb').read(); assert os.path.getsize(R + '/conform_orch_final_err.txt') == 0
co_t = time.strftime('%Y-%m-%d %H:%M:%S GMT', time.gmtime(os.path.getmtime(R + '/conform_orch_final_out.txt')))
ct = open(R + '/controls_table_output.txt', encoding='utf-8').read()
ct_n = re.search(r'rows with the fixed exit status and rule: (\d+) \| rows not as fixed: (\d+) \| rows reported either way: (\d+)', ct).groups(); ct_added = re.search(r'controls added by the subagent \(no fixed outcome of mine\): (\d+)', ct).group(1)
mk = open(R + '/make_checkout_output.txt', encoding='utf-8').read()
ck_start, ck_end = re.search(r'^start (.*)$', mk, re.M).group(1), re.search(r'^end (.*)$', mk, re.M).group(1)
ck_files = re.search(r"build directory copied: files in the repository's (\d+) \| in the clone's (\d+)", mk).groups(); assert ck_files[0] == ck_files[1]
assert 'new files compared by sha256: 8 | differing: 0' in mk and 'REC made: entries 0' in mk
pc = run('python3', '-I', R + '/baseline_paths_check_lvs.py'); pc_t = re.search(r'^time (.*? GMT)', pc).group(1); assert "blobs in the tree of the baseline: 50 of 50 | worktree file with the blob's bytes: 50 of 50" in pc
stands = f"""Hand-back 2d is received (`PHASE 2D COMPLETE`). All times 2026-12-13 GMT.

- My script audits of a copy of your record, for the calls after my Phase 2b message (Phases 2b, 2c and 2d):
  {calls} tool calls, {bash} of them commands; {multi} messages with more than one tool call; {nocd} commands without the leading
  `cd`, {cd2} with a second `cd`; {rel} commands naming a repository path in relative form; {err} error-flagged results;
  {touch[0]} calls naming the original checkout, {touch[1]} naming Turmites, {touch[2]} naming vant-hunts. The copy holds {hb} hand-back
  calls of yours and {marks} compaction marks (you reported a compaction note at the start of Phase 2: both statements
  go into the report, each under its party).
- The two stopped steps (2b, 2c): your remarks were right each time and I took all four. The wording that is now in
  the two driver files is my third; you found no remark on it. These are failures of mine and are in my list.
- State at {t_state}: HEAD `{head}` on `{branch}`; {len(st)} status lines ({len(st_all)} with
  every untracked file listed); {len(staged)} staged; {len(mod)} tracked files modified.
- The two files you changed in Phase 2d equal, byte for byte, the Phase 2 files with lines 2 to 10 of the shell
  driver replaced by my 13 lines and line 4 of `TheoremStatements.lean` replaced by my line (my script). The five
  outputs of development run 2 equal those of run 1 byte for byte ({same} of 5).
- FROZEN from now on, at these figures (the record and the seven source files):
{chr(10).join(rows)}
- My own checks of the final module bytes (none of them is repeated by you):
  - the exporter and nanoda chain, run of record, {n_start[11:]} to {n_end[11:]}: `Checked {n_checked} declarations with
    no errors`; {n_inv[0]} constants defined by the two modules, all safe, {n_inv[2]} with private names; the valid fixture
    accepted, the ill-typed and the forbidden-axiom fixtures rejected, and the four mutated exports (one per public
    target) each rejected with exit 101. Its source snapshot: {sv_n[0]} files, {sv_n[2]} equal to the worktree's files
    (my check at {sv_t[11:]});
  - my inventory against yours (your rerun after step 0b): {ic_n[0]} kernel names against {ic_n[1]}, the same set, kinds,
    defining modules and private flags; the rows of the driver's declarations table against my inventory:
    {rv_bad} differing;
  - the driver's expected statements against the statements Lean prints for my fixed target propositions:
    {sg_n} of 4 equal;
  - my conformance examples compiled against the final bytes at {co_t[11:]}: exit 0, empty standard
    error, the output ({c(co.count(b'\n'))} lines) identical to the run on the bytes of hand-back 1.
- Your 56 control rows of Phase 2: {ct_n[0]} with the exit status and rule I had fixed, {ct_n[1]} not as fixed, {ct_n[2]} that the
  brief let pass either way, {ct_added} added by you. Not rerun after Phase 2d except C15 and C16 (my decision; the
  checker, `KernelAudit.lean` and the expected statements did not change).
- A limit that stays and goes into the report: the checker's rule W9 accepts a public generated constant under a
  target (your control C23). The two modules have none, by my inventory and by yours."""
assert '{' not in stands and 'TODO' not in stands
values = f"""CK_MADE = {ck_start} to {ck_end[11:]}
REC_MADE = {ck_end} (the end of the same script run)
CK_BUILD_FILES = {c(ck_files[0])}
PATHS_CHECK = {pc_t}
STATUS_LINES = {len(st)}
"""
open(out_s, 'w', encoding='utf-8').write(stands + '\n'); open(out_v, 'w', encoding='utf-8').write(values)
print(stands); print('-----'); print(values)
