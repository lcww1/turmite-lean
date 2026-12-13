#!/usr/bin/env python3
"""Orchestrator (lvs): items F1 to F3, G, G2 and H of the session's figures for the Phase 4 brief, composed from the
outputs of the session's checks after hand-back 3 (each number is read from an output file and asserted).
Text only: reads files of the session's review folder, stats compiled objects by name, writes one file.
usage: python3 -I make_session_figures_part2_lvs.py <out (must not exist)>"""
import os, re, sys, time, textwrap
out = sys.argv[1]; assert not os.path.exists(out)
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'; R = SP + 'review_lvs/'
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/'
CK = SP + 'lvs_checkout/'
rd = lambda n: open(R + n, encoding='utf-8').read()
def one(pat, s, flags=0):
    m = re.findall(pat, s, flags); assert len(m) == 1, (pat, len(m)); return m[0]

# ---- F1
o = rd('outputs_identity_check_output.txt')
t_cmp = one(r'^time (2026-12-13 \d\d:\d\d:\d\d GMT)$', o, re.M)
assert 'its entries: 14 | the fourteen outputs, nothing else: True' in o
assert one(r'verifier outputs identical to docs/m2_north_edge_history_shortest_gap_evidence/ as blobs of a3d09ee7: (\d+ of \d+ \| as in the working tree: \d+ of \d+)', o) == '14 of 14 | as in the working tree: 14 of 14'
foc = re.findall(r'^(\S+) outputs identical to docs/m2_north_edge_history_shortest_gap_evidence/(\S+)/ as blobs of a3d09ee7: 5 of 5 \| as in the working tree: 5 of 5$', o, re.M)
assert [f[1] for f in foc] == ['focused_f2_f3', 'focused_top_right_cell', 'focused_lower_row_separation', 'focused_south_support_side', 'focused_first_contact_visit_count', 'focused_all_gap_sharing', 'focused'], foc
assert len(re.findall(r'entries 5 \| the five outputs, nothing else: True', o)) == 8
drv = re.findall(r'^scripts/plateau_\S+: sha256 [0-9a-f]{64} \| equal to its blob at a3d09ee7: (True|False)$', o, re.M)
assert drv == ['True'] * 35, len(drv)
three = re.findall(r'^(?:verifier|reference driver|audit script) \S+: sha256 [0-9a-f]{64}, \d+ lines \| the repository\'s file equal to its blob at a3d09ee7: (True) \| the checkout\'s file equal to that blob: (True)$', o, re.M)
assert len(three) == 3
assert len(re.findall(r'\| development run: identical$', o, re.M)) == 5
assert 'captured new signatures equal scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt byte for byte: True' in o
tc = re.findall(r'([0-9a-f]{64})\s+(\d+) bytes  mode 644  toolchain\.txt', o)
assert len(tc) == 9 and tc[0][1] == '159' and all(x == tc[1] for x in tc[1:]) and tc[1][1] == '106', tc
stream = one(r'^identity stream: header N = (\d+) \| records (\d+) \| distinct declaration identities (\d+)', o, re.M)
assert stream == ('96', '96', '96')
new5 = re.findall(r'^([0-9a-f]{64})\s+(\d+) bytes  mode 644  (\S+)  \| development run: identical$', o, re.M)
# the subagent's ten start and exit files
runs = []
for tag in 'parity f2f3 trc lrs sss fcv ags neh lvs build'.split():
    s = open(SP + 'lvs/record_%s_start.txt' % tag).read().split('\n')
    e = open(SP + 'lvs/record_%s_exit.txt' % tag).read().split('\n')
    assert e[0] == 'exit 0', (tag, e)
    hm = lambda l: one(r'^Sun Dec 13 (\d\d:\d\d:\d\d) UTC 2026$', l)
    n = open(SP + 'lvs/record_%s_run.txt' % tag, encoding='utf-8').read()
    runs.append((tag, hm(s[0]), hm(e[1]), n.count('\n'), n.rstrip('\n').split('\n')[-1]))
assert all(runs[i][2] < runs[i + 1][1] for i in range(9)), 'not serial'
assert [r[4] for r in runs[:9]] == ['verify_parity: PASS'] + ['verify_plateau_%s: PASS' % x for x in ('slide_failure', 'top_right_cell', 'lower_row_separation', 'south_support_side', 'first_contact_visit_count', 'all_gap_sharing', 'north_edge_history', 'last_visit_support_arcs')]
assert runs[9][4] == 'Build completed successfully (35 jobs).' and runs[9][3] == 1
rc = rd('runs_of_record_commands_output.txt'); assert 'commands found: 10' in rc and rc.count('| background call |') == 10 and rc.count('nice -n 19 ') == 10
ri = rd('rows_vs_inventory_record_output.txt')
assert 'records of the session\'s inventory: 33' in ri and 'differing rows 0' in ri and "names in the transcript: 33 (distinct 33) | rows of the table: 33" in ri
t_ri = one(r'^written (2026-12-13 \d\d:\d\d:\d\d) GMT$', ri, re.M)
F1 = ('F1. The runs of record (Phase 3), by the subagent\'s start and exit files as the session read them after hand-back 3: '
      'ten commands, each started once as a background call under `nice -n 19` (the session\'s listing of the '
      'commands as submitted, from its copy of the subagent\'s record), each `exit 0`, and serial: each start lies '
      'after the end before it. Start to end, GMT, 2026-12-13: ' +
      '; '.join('%s %s to %s (%d line%s)' % (('run %d (%s)' % (i + 1, r[0])) if i < 9 else 'the repository build', r[1], r[2], r[3], '' if r[3] == 1 else 's') for i, r in enumerate(runs)) +
      '. Last lines: the nine expected PASS lines and `Build completed successfully (35 jobs).` '
      'The session\'s own comparison (its script, ' + t_cmp + ', reading the destinations and `git show` of the '
      'parent\'s blobs): the verifier\'s destination holds exactly the fourteen outputs, 14 of 14 identical to the '
      'blobs of a3d09ee7 under `docs/m2_north_edge_history_shortest_gap_evidence/` and to the working-tree files; '
      'each of the seven inherited focused destinations holds exactly its five outputs, 5 of 5 identical to the blobs '
      'of the mapped folder and to the working-tree files (7 x 5 = 35; 49 in all). The thirty-five files of the '
      'seven inherited drivers, the verifier, its reference driver and its audit script equal their blobs at '
      'a3d09ee7 in the worktree (the three last also in the checkout), so the runs ran the accepted programs. '
      'The identity stream among the fourteen: header 96, 96 records, 96 distinct identities (the session\'s own '
      'decoder). `toolchain.txt`: the verifier\'s has 159 bytes (a Lean line and a Lake line), the eight focused '
      'ones 106 bytes with one digest (the Lean line); each inherited one equals its blob. '
      'The NEW driver\'s destination holds exactly five files, each identical to the same-named file of its '
      'development run 2: ' + '; '.join('`%s` %s bytes, sha256 %s' % (n, b, h) for h, b, n in new5) +
      '. Its captured statements equal `scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt` '
      'byte for byte. Its declarations table and audit transcript against the session\'s own inventory (made from '
      'the objects of the isolated snapshot of the nanoda run of record; the session\'s script, ' + t_ri + ' GMT): 33 '
      'names, 33 rows, 0 differing in name, defining module or kind.')

# ---- F2
v = rd('verifier_output_diff_kinds_output.txt')
t_v = one(r'^written (2026-12-13 \d\d:\d\d:\d\d) GMT$', v, re.M)
assert 'lines: this run 1267, previous run 1182' in v
assert "this run, lines by kind: {'Built': 93, 'Replayed': 24, 'not a progress line': 1150}" in v
assert "previous run, lines by kind: {'Replayed': 32, 'not a progress line': 1150}" in v
assert 'only in this run 119, only in the previous run 34' in v
assert "only in this run, by kind: {'Built': 93, 'Replayed': 8, 'not a progress line': 18}" in v
assert "only in the previous run, by kind: {'Replayed': 16, 'not a progress line': 18}" in v
assert 'differing lines that are not progress lines: 18 and 18 | the two lists equal as multisets: True' in v
assert 'equal as multisets: True | equal in order: False' in v
assert 'Built modules of this run under TurmiteLean.Parity.: 84' in v
assert 'lines containing warning or error (any case): this run 0, previous run 0' in v
others = eval(one(r'Built modules of this run under TurmiteLean\.Parity\.: 84 \| others: (\[.*\])$', v, re.M)); assert len(others) == 9
cap = open(SP + 'lvs/record_parity_run.txt', encoding='utf-8').read().split('\n')
built = [m.group(1) for l in cap for m in [re.match(r'^\S \[\d+/\d+\] Built (\S+)', l)] if m]; assert len(built) == 93 == len(set(built))
copy_end = time.mktime(time.strptime('2026-12-13 01:27:58', '%Y-%m-%d %H:%M:%S')) - time.timezone
ol = lambda base, m: base + '.lake/build/lib/lean/' + m.replace('.', '/') + '.olean'
wt_absent = sum(1 for m in built if not os.path.exists(ol(WT, m)))
wt_before = sum(1 for m in built if os.path.exists(ol(WT, m)) and os.stat(ol(WT, m)).st_mtime <= copy_end)
wt_after = sum(1 for m in built if os.path.exists(ol(WT, m)) and os.stat(ol(WT, m)).st_mtime > copy_end)
ck_have = sum(1 for m in built if os.path.exists(ol(CK, m)) and os.stat(ol(CK, m)).st_mtime > copy_end)
assert wt_before == 0 and wt_absent + wt_after == 93 and ck_have == 93, (wt_absent, wt_before, wt_after, ck_have)
F2 = ('F2. The captured output of run 1 against the previous run\'s `verify_parity_output.txt` (a blob of a3d09ee7; the '
      'commission leaves this file out of the fourteen): NOT identical, and the difference is Lake\'s progress '
      'reporting only (the session\'s script, ' + t_v + ' GMT): 1267 lines against 1182; each has 1150 lines that are '
      'not progress lines, equal as multisets (not in order: 18 such lines on each side stand at another position — '
      'the same 18 as a multiset; by the subagent\'s account they are messages that Lake prints under a progress line '
      'of three modules); progress lines: 93 `Built` and 24 `Replayed` in '
      'this run, 32 `Replayed` and no `Built` in the previous one; 0 lines with `warning` or `error` in either. The 93 '
      'modules that this run compiled are 84 under `TurmiteLean.Parity.` and 9 under `TurmiteLean.Highways.`; by '
      'file times none of the 93 had a compiled object in the worktree\'s build directory when the checkout\'s copy '
      'of it was made (%d have none there now, %d have one written after the copy), and all 93 have one in the '
      'checkout written after the copy was made. The session\'s reading: the worktree is a fresh one whose build directory held only what this round had '
      'built, so the verifier compiled the rest for the first time; the previous run was made where they were already built.' % (wt_absent, wt_after))

# ---- F3
mk = rd('make_checkout_output.txt')
assert 'start 2026-12-13 01:27:45 GMT' in mk and 'end 2026-12-13 01:27:58 GMT' in mk
assert 'clone: tracked files 12380 | status entries 0' in mk and 'new files compared by sha256: 8 | differing: 0' in mk
assert "build directory copied: files in the repository's 1672 | in the clone's 1672" in mk
assert 'the verifier\'s destination in the clone does not exist: yes' in mk and 'REC made: entries 0' in mk
assert 'trees equal (clone HEAD^{tree} = repository HEAD^{tree}): 505c0420877355c1d541d16e3c6a3a13f13a3777 505c0420877355c1d541d16e3c6a3a13f13a3777' in mk
wc_ = rd('record_run_writes_checkout_output.txt'); wr = rd('record_run_writes_repository_output.txt')
ckl = [l for l in wc_.split('\n') if re.match(r'^\d\d:\d\d:\d\d  ', l)]
assert len(ckl) == 20 and sum('docs/m2_last_visit_support_arcs_parity_outputs/' in l for l in ckl) == 14
six = [l for l in ckl if 'tracked at the baseline: yes; differs from the baseline now: no' in l]; assert len(six) == 6 and all('/TheoremStatements.lean' in l for l in six)
assert 'of them with a modification time inside the window: 744' in wc_
assert one(r'== files outside \.git and \.lake with a modification time inside the window ==\n(.*?)== every file', wr, re.S) == ''
assert 'newest file under .lake: 2026-12-13 01:48:31 GMT' in wr
assert runs[6][1] <= '01:48:31' <= runs[6][2] and runs[1][1] > '01:40:39'
assert 'of them with a modification time inside the window: 56' in wr and 'window 2026-12-13 01:29:47 to 2026-12-13 01:55:57 GMT' in wr
F3 = ('F3. The disposable checkout (`SP/lvs_checkout`): made by the session with one script run, 2026-12-13 01:27:45 to '
      '01:27:58 GMT, after the eight files were frozen: a `git clone --no-local --single-branch` of the worktree\'s '
      'one branch (git\'s transport between two local directories; no network) at a3d09ee7 — 12,380 tracked files, '
      'status empty, the same tree id as the worktree\'s HEAD — plus byte copies of the eight new files (the two '
      'modules, the five driver files, the record; 8 compared by sha256, 0 differing) and a copy-on-write copy of '
      'the worktree\'s `.lake/build` (1,672 files in each). It holds no untracked file of the original checkout: a clone '
      'copies committed objects only, and the worktree it was made from holds this milestone\'s files only. Run 1 ran in it '
      'with the destination `docs/m2_last_visit_support_arcs_parity_outputs` (a fresh ordinary directory under '
      '`docs/`; the name does not end in `_evidence`). What run 1 wrote there, by modification time (the session\'s '
      'check): the fourteen outputs; six tracked `scripts/*/TheoremStatements.lean` files, rewritten with unchanged '
      'content (none differs from the baseline); 744 files under `.lake`. Its status afterwards: the three lines of '
      'the new files and the outputs folder; no tracked file modified. In the WORKTREE, in the whole of Phase 3 '
      '(01:29:47 to 01:55:57): no file outside `.git` and `.lake` has a modification time in that window; 56 files '
      'under `.lake` do (the newest at 01:48:31, during run 7). The seven inherited focused runs and the new driver\'s run '
      'wrote to eight distinct fresh folders under `SP/lvs_record` (made empty by the same script; none existed '
      'before its run, by the subagent\'s preflight). The checkout is not part of the commit.')

# ---- G
tb = open(R + 'tracked_baseline_check_after_phase3.txt', encoding='utf-8').read().split('\n')[:-1]
assert len(tb) == 12380 and all(l.endswith(': OK') for l in tb)
oc = rd('original_checkout_state_after_phase3_output.txt')
assert 'paths in the tree of a3d09ee7: 12380 | *.lean: 838 | docs/m6_*: 1321 | under scripts/: 86' in oc
bl = SP + 'baseline_lvs/'
nl = lambda p: sum(1 for _ in open(p, encoding='utf-8', errors='surrogateescape'))
assert nl(bl + 'tracked.sha256') == 12380 and nl(bl + 'archives_all.sha256') == 11617 == nl(bl + 'archives_tracked.sha256') and nl(bl + 'archives_all.txt') == 117
G = ('G. The worktree\'s baseline lists (made by the session on 2026-12-12, 23:54:30 to 23:54:50 GMT, before any new '
     'file existed): 12,380 tracked files with their sha256; 117 earlier archive directories under `docs/` holding '
     '11,617 files on disk, the same 11,617 as tracked. The tree of a3d09ee7 has 12,380 paths, 838 ending in `.lean` and '
     '1,321 under `docs/m6_*` (git, read on 2026-12-13 01:59 GMT). The session\'s re-hash of all 12,380 tracked files '
     'after Phase 3 (01:59:38 to 01:59:43 GMT): 12,380 OK, 0 other. The worktree\'s status at 01:57:33 GMT: HEAD '
     'a3d09ee7 on the new branch; the three lines of the new directories and the record (8 files); nothing staged; '
     'no tracked file modified; with ignored entries shown, the only one is `.lake/`. So no inherited path has changed and no file '
     'has been added inside an earlier archive — at that time; the commit\'s own tree is compared after the commit.')

# ---- G2
assert 'archived private list: 1514 lines | its sha256 e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c | equals the expected digest: True | its line in the archive checksum list matches: True' in oc
assert 're-hash of exactly the listed files: 1514 listed, 1514 with the listed content, 0 missing | sha256 of the re-hash list e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c | equals expected: True' in oc
assert 'status entries: 27 | untracked (??): 27 | staged or tracked-modified: 0' in oc and 'staged paths: 0 | tracked paths differing from the index: 0' in oc
assert 'HEAD a3d09ee7552b9c49e2bb9e47fb9b5db48547c471 | branch lean/m2-p3-north-edge-history-forcing-audit-2026-12-12' in oc
assert 'untracked files in all: 1964 | in the private list: 1514 | additional (aggregate): 450' in oc
assert 'local branches: 116 | tags: 4 | linked worktrees listed: 2' in oc
ck = open(SP + 'lvs_orchestrator_clock.txt', encoding='utf-8').read()
e2 = one(r'^2026-12-12 23:51:58 GMT  (READ-ONLY VERIFICATION of the original checkout at 23:51:05 GMT.*)$', ck, re.M)
for s in ('27 status entries all untracked, 0 staged, 0 tracked differing from the index', '1,514 with the listed content, digest e08e7b78...d48c',
          'Additional untracked files (the other party\'s): 151 at that time', '115 branches, 4 tags, 1 worktree'): assert s in e2, s
assert nl(R + 'before_start_extras_PRIVATE.sha256') == 151 and nl(R + 'after_phase3_extras_PRIVATE.sha256') == 450
G2 = ('G2. The ORIGINAL checkout, by the session\'s read-only checks (git queries and content hashing; the session '
      'wrote nothing there, and the subagent was told never to touch it). Twice so far: on 2026-12-12 at 23:51:05 GMT, '
      'before the worktree was created, and on 2026-12-13 at 01:59:52 GMT, after Phase 3. Both times: HEAD a3d09ee7 on '
      'its own branch; 27 status entries, all untracked; nothing staged; no tracked file modified; the archived '
      'private list verifies (1,514 lines, sha256 e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c, and '
      'its line in the archive\'s checksum list); the re-hash of exactly its listed files by the content-list method '
      'gives 1,514 files with the listed content, none missing, and the same digest. Additional untracked files, by '
      'aggregate count only: 151 at the first check, 450 at the second (another party is working there; the '
      'commission expects the count to change). Between the two checks the repository\'s shared git directory '
      'changed by the session\'s one command of item A5: local branches 115 to 116, linked worktrees 1 to 2. The '
      'session repeats the check before the commit and after it; the outputs go to `orchestrator_checks/` (the two '
      'lists that each check writes hold file names and stay outside the repository).')

# ---- H
co = rd('cross_overlap_output_P3.txt')
win = re.findall(r'^window (\d): \S+ -> \S+ \| tool calls of the subagent in it: (\d+)$', co, re.M)
assert [int(w[1]) for w in win] == [108, 48, 7, 5, 22, 375]
assert 'calls of the session that intersect a working window of the subagent: 0 | calls whose end is unknown: 0' in co
pc = rd('subagent_process_commands_output_P3.txt')
assert pc.startswith('Bash calls in the record: 110 | calls that start lake, lean, the verifier or a focused driver: 31 | starts in them: 39 | of them with nice -n 19 in front: 39')
assert 'listed calls that start before the end of the listed call before them (stamps compared to the millisecond): 0' in pc and 'of the listed calls: foreground 17, background 14' in pc
au = {k: rd('audits_%s.txt' % k) for k in ('P1', 'P2', 'P2bcd', 'P3')}
def au1(k, pat): return one(pat, au[k], re.M)
calls = [au1(k, r'^tool calls since \S+: (\d+) ') for k in ('P1', 'P2', 'P2bcd', 'P3')]; assert calls == ['108', '48', '34', '375']
multi = [au1(k, r'^messages with more than one tool call: (.*)$') for k in ('P1', 'P2', 'P2bcd', 'P3')]
assert multi == ["[['Read', 'Read'], ['Edit', 'Edit']]", '[]', '[]', "[['Read', 'Read'], ['Read', 'Read']]"], multi
for k in au:
    assert re.search(r'^Bash: \d+ \| without the leading cd: 0 \| with another cd: 0$', au[k], re.M), k
    assert re.search(r'\| network: 0 \| git mutations: 0 \| rm: 0 \|', au[k]), k
    assert re.search(r'^Read: \d+ \| under the session\'s review folders: \[\] \| closed modules: 0$', au[k], re.M), k
import subprocess
def errs(start):
    r = subprocess.run([sys.executable, '-I', R + 'error_results_lvs.py', R + 'agent_transcript_P3.jsonl', start], capture_output=True, check=True).stdout.decode()
    return len(re.findall(r'^--- error-flagged result \d+: result stamp (\S+);', r, re.M)), len(re.findall(r'^File does not exist', r, re.M)), re.findall(r'^--- error-flagged result \d+: result stamp (\S+);.*tool (\S+);', r, re.M)
n_all, nf_all, lst = errs('2026-12-13T00:03:50'); n3, nf3, _ = errs('2026-12-13T01:29:40')
assert (n3, nf3) == (158, 157), (n3, nf3)
before3 = [(s, t) for s, t in lst if s < '2026-12-13T01:29:40']
cm = subprocess.run([sys.executable, '-I', R + 'subagent_compaction_marks_lvs.py', R + 'agent_transcript_P3.jsonl'], capture_output=True, check=True).stdout.decode()
assert '2325 record lines' in cm and '| compaction marks: 1 | hand-back calls: 6 | tool calls: 565' in cm
mark = one(r'^   (\S+)  COMPACTION MARK \(type system, subtype compact_boundary\)$', cm, re.M); assert mark == '2026-12-13T01:37:21.265Z'
import json
ME = '/Users/liamwelsh/.claude/projects/-Users-liamwelsh-Claude-Turmites--claude-worktrees-m2-reachability-anchors-6967ba/8c0c61ff-8ad6-4082-8493-713316c37b97.jsonl'
mine = []
for line in open(ME, encoding='utf-8'):
    if 'compact_boundary' not in line: continue
    try: x = json.loads(line)
    except Exception: continue
    if x.get('type') == 'system' and x.get('subtype') == 'compact_boundary' and (x.get('timestamp') or '') >= '2026-12-12T23:47:24': mine.append(x['timestamp'])
assert all(t.startswith('2026-12-13T') for t in mine) and len(mine) == 5 and mine[1][11:19] == '00:53:41' and '2026-12-13T00:51:37.991' < mine[1] < '2026-12-13T01:09:52.477' and '2026-12-13T00:03:59.052' < mine[0] < '2026-12-13T00:44:17.676'
hb2 = rd('subagent_handback_P2.txt').split('\n')
assert hb2[4].startswith('**Context compaction: yes.** At the start of Phase 2 the harness showed "Instruction files were re-read after the conversation was compacted"')
assert 'Context compaction: none.' in rd('subagent_handback_P1.txt') and 'none observed in Phases 2b to 2d' in rd('subagent_handback_P2d.txt')
H = ('H. The session\'s counts from its copy of the subagent\'s record (copied 2026-12-13 01:56:23 GMT after hand-back 3; '
     '2,325 record lines; script audits of submitted tool inputs, never a reading of the record): 565 tool calls, 6 '
     'hand-back calls; by phase: Phase 1 108, Phase 2 48, Phases 2b, 2c and 2d 7, 5 and 22, Phase 3 375 (of them 334 '
     'Read calls, 226 of these stamped while run 1 was going, 01:31:56 to 01:40:39). Bash calls 110: none without the leading `cd`, none with a second '
     '`cd`, no git mutation, no network command, no `rm`. Calls that start Lake, Lean, the verifier or a focused '
     'driver: 31, with 39 starts, all 39 under `nice -n 19`; 17 foreground and 14 background; none starts before the '
     'end of the one before it. Messages with more than one tool call: 4 (Phase 1: two Read calls, and two Edit '
     'calls; Phase 3: two Read calls, twice). Read calls of a closed module: 0; Read calls under the session\'s '
     'review folders: 0. Error-flagged results: ' + str(n_all) + ' in all — ' + str(len(before3)) + ' before Phase 3 (' +
     ', '.join('%s %s' % (t, s[11:19]) for s, t in before3) + ') and 158 in Phase 3, of which 157 are Read calls of an '
     'exit file `record_<tag>_exit.txt` that did not exist yet ("File does not exist"; the Phase 3 brief forbade Bash '
     'commands between a launch and its completion notice, not Read calls) and 1 an Edit refused for an ambiguous anchor. '
     'COMPACTION MARKS in the copy: 1, stamped ' + mark + ' (during run 1; the tool calls next to it are Read calls '
     'stamped 01:37:21 and 01:37:34). It is the only mark in the copy: none lies in Phases 1 to 2d. The subagent\'s hand-back 2 reports that at the '
     'start of Phase 2 the harness showed it a note that instruction files were re-read after a compaction; the copy '
     'holds no mark there. The session\'s OWN context was compacted ' + str(len(mine)) + ' times since the commission arrived (its '
     'own record: ' + ', '.join(t[11:19] for t in mine) + ' GMT on 2026-12-13), the first of them inside the subagent\'s '
     'Phase 1 window (its hand-back 1 reports no compaction) and the second inside its Phase 2 window; whether the '
     'note the subagent saw stems from the second, the session did not establish. The session\'s own process-starting calls: 8, '
     'the last at 01:27:37, none inside a working window of the subagent (six windows from the session\'s message '
     'stamps to the subagent\'s hand-back calls).')
W = lambda s: textwrap.fill(s, width=116, subsequent_indent='    ', break_long_words=False, break_on_hyphens=False)
open(out, 'w', encoding='utf-8').write('\n\n'.join(W(x) for x in (F1, F2, F3, G, G2, H)) + '\n')
print('written', out, '| lines', sum(1 for _ in open(out, encoding='utf-8')), '| facts: wt_absent %d wt_after %d | errors all %d, before P3 %s' % (wt_absent, wt_after, n_all, before3))
