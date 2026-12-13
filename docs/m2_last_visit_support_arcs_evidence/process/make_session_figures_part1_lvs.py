#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): compose items A to E of the session's figures for the
report (what the session itself measured or decided). Figures are taken by this script from the session's captured
outputs, from read-only git queries of the worktree and from the files; sentences on what happened when rest on the
session's clock file and on its own record (stamps). Writes one file (refuses to overwrite) and prints it.
usage: python3 -I make_session_figures_part1_lvs.py <out>"""
import hashlib, json, os, re, subprocess, sys, time
out = sys.argv[1]; assert not os.path.exists(out)
SP = '/private/tmp/claude-501/s/287161708042/scratchpad'; R = SP + '/review_lvs'
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
ME = '/Users/liamwelsh/.claude/projects/-Users-liamwelsh-Claude-Turmites--claude-worktrees-m2-reachability-anchors-6967ba/8c0c61ff-8ad6-4082-8493-713316c37b97.jsonl'
rd = lambda p: open(p, encoding='utf-8').read()
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
nl = lambda p: open(p, 'rb').read().count(b'\n')
c = lambda n: format(int(n), ',')
mt = lambda p: time.strftime('%Y-%m-%d %H:%M:%S GMT', time.gmtime(os.path.getmtime(p)))
g = lambda *x: subprocess.run(['git', '--no-optional-locks', '-C', WT, *x], capture_output=True, text=True, check=True).stdout.strip()
BASE = 'a3d09ee7552b9c49e2bb9e47fb9b5db48547c471'
# --- A
stamps = {}
for line in open(ME, encoding='utf-8'):
    try: r = json.loads(line)
    except Exception: continue
    if r.get('type') == 'user' and r.get('timestamp') in ('2026-12-12T21:31:11.595Z', '2026-12-12T23:41:24.121Z', '2026-12-12T23:47:24.305Z'):
        cc = r['message']['content']; t = cc if isinstance(cc, str) else ''.join(x.get('text', '') for x in cc if isinstance(x, dict))
        stamps[r['timestamp']] = t
assert len(stamps) == 3 and 'Carry forward' in stamps['2026-12-12T23:41:24.121Z'] and len(stamps['2026-12-12T23:41:24.121Z']) == 13
assert 'as a paper-audit milestone, subject to three wording cor' in stamps['2026-12-12T21:31:11.595Z']
p1 = g('rev-list', '--parents', '-n', '1', BASE).split(); p2 = g('rev-list', '--parents', '-n', '1', p1[1]).split()
assert len(p1) == 2 and len(p2) == 2
pin = g('show', BASE + ':lean-toolchain'); assert pin == 'leanprover/lean4:v4.34.1'
clock = rd(SP + '/lvs_orchestrator_clock.txt')
e = [l for l in clock.split('\n') if l.startswith('2026-12-12 23:51:58 GMT')][0]
for s in ('at 23:51:05 GMT', '0 staged, 0 tracked differing from the index', '12,380 paths in the tree (838 .lean, 1,321 docs/m6_*',
          '(working file identical)', '0 remote branches containing a3d09ee7 or 757cc56e', '1,514 lines, sha256 e08e7b78...d48c',
          're-hash of exactly its files: 1,514 with the listed content, digest e08e7b78...d48c', 'Additional untracked files (the other party\'s): 151 at that time'):
    assert s in e, s
e2 = [l for l in clock.split('\n') if l.startswith('2026-12-12 23:58:42 GMT')][0]
for s in ('lake build 23:52:05 to 23:53:12, exit 0, 35 jobs', '23:53:22 to 23:55:34, exit 0, 197 jobs', '12,380 tracked, 117 archive directories with 11,617 files on disk = tracked',
          'elaborated at 23:55:54, exit 0, empty stderr', 'PLACED by one cp -n at 23:58:06 GMT'):
    assert s in e2, s
reflog = g('reflog', 'show', '--date=iso-strict', 'lean/m2-last-visit-two-support-arcs-2026-12-12').split('\n')[-1]
wt_made = re.search(r'@\{(2026-12-12T23:51:36Z)\}: branch: Created from ' + BASE, reflog).group(1)
branch = g('branch', '--show-current')
# --- B, C
tf = SP + '/lvs_inputs_open/targets_fixed.lean'; tfo = SP + '/lvs_inputs_open/targets_fixed_out.txt'
cf = R + '/conform_orch_draft1.lean'; cfl = rd(cf).split('\n')
ex = [i + 1 for i, l in enumerate(cfl) if l.startswith('example')]
assert ex == [19, 34, 50, 66, 73, 85, 96, 109, 147, 170, 203, 215, 221]
chk = [i + 1 for i, l in enumerate(cfl) if l.startswith('#check @')]; pax = [i + 1 for i, l in enumerate(cfl) if l.startswith('#print axioms')]
assert len(chk) == 4 and len(pax) == 4
o1, o2 = R + '/conform_orch_draft1_out.txt', R + '/conform_orch_final_out.txt'
assert sha(o1) == sha(o2) and os.path.getsize(R + '/conform_orch_draft1_err.txt') == 0 == os.path.getsize(R + '/conform_orch_final_err.txt')
co = rd(o2); assert len(re.findall(r"depends on axioms: \[propext,\n Classical\.choice,\n Quot\.sound\]", co)) == 4 and not re.search(r'error|warning', co, re.I)
sg = rd(R + '/signatures_vs_targets_output.txt'); assert len(re.findall(r'equals my printed target after the stated normalisation: True', sg)) == 4
ic = rd(R + '/inventory_compare_output_record.txt')
parts = dict(((m.group(1), m.group(3), m.group(4)), int(m.group(5))) for m in re.finditer(r'^\s+(\S+)\s+(thm)\s+(private|public)\s+(declared|generated)\s+(\d+)$', ic, re.M))
assert sum(parts.values()) == 33
deps = re.search(r"dependency lists \(as its lines give them\): (\{.*\})", ic).group(1)
rh = rd(R + '/reproved_helpers_compare_output.txt')
h1 = re.search(r'history_label_succ: SupportArcs\.lean lines (\d+) to (\d+) \((\d+) lines\) \| ShortestGap\.lean lines (\d+) to (\d+) \((\d+) lines\) \| identical line by line: True', rh).groups()
h2 = re.search(r'onGamma_succ_xor_succ_succ: SupportArcs\.lean lines (\d+) to (\d+) \((\d+) lines\) \| ShortestGap\.lean lines (\d+) to (\d+) \((\d+) lines\) \| identical line by line: True', rh).groups()
rh_t = re.search(r'^time (.*? GMT)', rh).group(1)
rv = rd(R + '/rows_vs_inventory_dev_output.txt'); assert 'differing rows 0' in rv
dv = rd(R + '/driver_vs_model_output.txt'); hunks = dict(re.findall(r'^===== (\S+) \(model.*?after the inverse replacements: identical False \| hunks (\d+)', dv, re.M | re.S))
# --- D
def nan(p):
    t = rd(p); d = {}
    d['start'], d['end'] = re.search(r'^START (.*)$', t, re.M).group(1), re.search(r'^END (.*)$', t, re.M).group(1)
    d['mods'] = re.search(r'modules in the closure: (\d+) \(new PlateauLastVisitSupportArcs modules (\d+), other modules (\d+)\)', t).groups()
    d['built'] = re.search(r'built (\d+) modules in ([\d.]+) s; objects: (\d+)', t).groups()
    d['checked'] = re.search(r'nanoda stdout: Checked (\d+) declarations with no errors', t).group(1)
    d['stderr'] = re.search(r'nanoda stderr bytes: (\d+)', t).group(1)
    d['export'] = re.search(r'export bytes: (\d+) \| sha256 ([0-9a-f]{64})', t).groups()
    d['sum'] = json.loads(re.search(r'^(\{"tag": "focused".*\})$', t, re.M).group(1))
    d['inv'] = re.search(r'constants defined by the new modules: (\d+) \| safe (\d+) \(private (\d+)\) \| partial helpers (\d+)', t).groups()
    d['clos'] = re.findall(r"PlateauLastVisitSupportArcs\.(\S+) \{'declarations': (\d+), 'new_modules': (\d+), 'other_project': (\d+), 'axioms': \['Classical\.choice', 'Quot\.sound', 'propext'\]\}", t)
    d['readback'] = re.search(r'read-back stdout: (.*)', t).group(1)
    d['ctl'] = re.findall(r'control (valid|illtyped|forbidden)\s+exit\s+(\d+) \(expected\s+(\d+)\)', t)
    d['mut'] = re.findall(r'===== s07 (\S+) \S+\nmutated record: line (\d+) of the export;.*\n.*\n.*\ncontrol-mutated-\S+ exit (\d+) wall_s', t)
    d['tools'] = re.findall(r'^tool (\S+): sha256 ([0-9a-f]{64}) \| equals the committed manifest of the reviewed audit: True$', t, re.M)
    d['bydef'] = json.loads(re.search(r'^(\{\n "records".*?\n\})$', t, re.M | re.S).group(1))
    d['closed'] = re.search(r'closed Replay modules in the closure \(names only\): \[([^\]]*)\]', t).group(1)
    assert not re.search(r'^FAILED', t, re.M) and 'tool hashes unchanged after the run' in t and len(d['tools']) == 3 and len(d['clos']) == 4 and len(d['mut']) == 4
    assert d['ctl'] == [('valid', '0', '0'), ('illtyped', '101', '101'), ('forbidden', '1', '1')] and all(m[2] == '101' for m in d['mut'])
    return d
ND, NR = nan(R + '/nanoda_run_dev.txt'), nan(R + '/nanoda_run_record.txt')
assert ND['export'] == NR['export'] and ND['checked'] == NR['checked'] and ND['clos'] == NR['clos']
S = NR['sum']; bd = NR['bydef']['by_defining_module']; assert sum(bd.values()) == int(NR['checked'])
sv = rd(R + '/snapshot_vs_worktree_output.txt'); sv_t = re.search(r'^time (.*? GMT)', sv).group(1)
assert 'snapshot manifest lines: 191 | snapshot files with the manifest digest: 191 | equal to the worktree file now: 191' in sv and 'tracked at a3d09ee7: 189, of them equal to the baseline blob: 189 | not tracked at the baseline: 2' in sv
cm = subprocess.run(['python3', '-I', R + '/subagent_compaction_marks_lvs.py', R + '/agent_transcript_P2d.jsonl'], capture_output=True, text=True, check=True).stdout
hb = re.findall(r'(2026-12-13T[\d:.]+Z)  HAND-BACK call of the subagent', cm); msg = re.findall(r'(2026-12-13T[\d:.]+Z)  message to the agent', cm)
assert hb[0] == '2026-12-13T00:44:17.676Z' and hb[1] == '2026-12-13T01:09:52.477Z' and '2026-12-13T00:51:38.033Z' in msg and '2026-12-13T01:15:46.259Z' in msg
# --- E
ct = rd(R + '/controls_table_output.txt')
ct_rows = re.search(r"rows: (\d+) \| distinct control names: (\d+) \| by program: (\{.*\})", ct).groups(); ct_exit = re.search(r'by exit status: (\{.*\})', ct).group(1)
ct_n = re.search(r'rows with the fixed exit status and rule: (\d+) \| rows not as fixed: (\d+) \| rows reported either way: (\d+)', ct).groups(); ct_add = re.search(r'controls added by the subagent \(no fixed outcome of mine\): (\d+)', ct).group(1)
res = rd(SP + '/lvs/controls/results.txt')
assert len(re.findall(r'^C17sig_\S+ \| 1 \| W10: ', res, re.M)) == 4 and len(re.findall(r'^C17inv_\S+ \| 1 \| W4: ', res, re.M)) == 4
assert mt(cf) == '2026-12-13 00:05:58 GMT', mt(cf)
ct_rules = re.search(r'rules met at least once among the rejected rows: (\[.*\])', ct).group(1)
r2d = [l for l in rd(SP + '/lvs/controls/results_2d.txt').split('\n') if l.strip()][1:]; assert len(r2d) == 2 and all(l.split(' | ')[1] == '2' for l in r2d)
mutrows = '\n'.join('      %s: mutated line %s of the export, rejected with exit %s' % (n, c(l), x) for n, l, x in NR['mut'])
closrows = '\n'.join('      %s: %s declarations, of them %s new constants and %s other constants of this project' % (n, c(a), b, c(o)) for n, a, b, o in NR['clos'])
txt = f"""SESSION FIGURES, items A to E (the orchestrating session's own measurements and decisions; composed by script
{time.strftime('%Y-%m-%d %H:%M:%S GMT', time.gmtime())}). Times are GMT with their dates. "The session" is the orchestrating Claude Fable 5.2 session.

A1. The review. On 2026-12-12 at 21:31:11 GMT the author pasted one text into the session's chat: a review of commit
    {BASE[:8]} whose opening sentence accepts that commit as a paper-audit milestone subject to three wording
    corrections. The session treated it as a review, not as a commission. On 2026-12-12 at 23:41:24 GMT the author
    answered the session's question about those corrections with the words "Carry forward" (no commit for them
    alone). The commission of this milestone arrived on 2026-12-12 at 23:47:24 GMT, one pasted text with no typed
    words. The subagent has seen neither the review's text nor that exchange; what it knows of them is this item. For what the review holds, the report relies
    on the commission's own words.
A2. The commits, by read-only git queries of the session (at the start, 2026-12-12 23:51:05 GMT, in the original
    checkout; again in the worktree on 2026-12-13): {p1[0]} has the sole parent
    {p1[1]}, whose sole parent is {p2[1]}. At the start no
    remote branch contained either of the first two. The blob `lean-toolchain` at {BASE[:8]} reads `{pin}`, and
    the working file of the original checkout was identical to it.
A3. The original checkout's tracked worktree and index at the start (2026-12-12 23:51:05 GMT, read-only): HEAD
    {BASE[:8]}; 0 staged paths; 0 tracked files differing from the index; 12,380 paths in the tree of HEAD, of
    them 838 Lean files and 1,321 paths under `docs/m6_*`.
A4. The private baseline at the start (same time): the archived list verified against the commission's figures
    (1,514 lines; sha256 e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c); the session re-hashed
    exactly its listed files in the original checkout: 1,514 with the listed content, the digest of the re-hash
    list equal to the commission's. Additional untracked files at that time: 151 (aggregate count; another party's
    work in progress). The figures at the end of the round are item G2.
A5. The isolated worktree. Created by the session with ONE command on {wt_made[:10]} at {wt_made[11:19]} GMT (the
    branch's reflog): `git worktree add -b {branch} <fresh directory> {BASE[:8]}`,
    the fresh directory being under the prefix that the commission authorises. This command wrote into the
    repository's shared git directory the new branch ref (with its reflog) and the registration of the linked
    worktree; the session wrote nothing else there and nothing in the original checkout's working files, index
    or branch selection. The worktree started with no build products; the session ran the baseline builds in it
    on 2026-12-12 (`lake build` 23:52:05 to 23:53:12, exit 0, 35 jobs; `lake build
    TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion` 23:53:22 to 23:55:34, exit 0, 197 jobs) and took
    the baseline lists of the worktree (item G).
A6. The machine (LW-MacBook-Air-M2) was shared: another party's Lake and Lean builds ran on it during the round.
    The session saw this in one process listing of its own on 2026-12-13 at 00:06:30 GMT; it stopped none of
    those processes and afterwards looked at processes only by count or by its own process ids. Durations of this
    round's runs therefore say nothing about the proofs.

B1. The targets were fixed by the session BEFORE the first brief: `targets_fixed.lean` ({nl(tf)} lines, sha256
    {sha(tf)}), six propositions as `#check (P : Prop)` lines (A, B, C, D and the
    two contract propositions of the commission's section 3), elaborated against the baseline library on
    2026-12-12 at 23:55:54 GMT (exit 0, empty standard error). Nothing is proved or defined in that file.
B2. Decision of the session: in B and C the three clauses of Last(k) are ONE hypothesis, the conjunction
    `k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧ (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0)`
    in the commission's order. (The session's example at line 73 of its conformance file applies B and C with the
    three clauses as separate hypotheses.)
B3. Decisions of the session on names and layout: the module directory `TurmiteLean/Highways/PlateauLastVisitSupportArcs`
    with two modules, `LastVisit` (A, B, C) and `SupportArcs` (D), neither importing the other (two import
    roots); the names of B, C and D (`topRight_cell_last_pass_exchanged`,
    `topRight_cell_side_history_eq_natParity_last_pass`, `not_both_entry_sides_support_of_gap_three`; A's name is
    the commission's); the driver directory `scripts/plateau_last_visit_support_arcs`; the stem
    `m2_last_visit_support_arcs` under `docs/`. Each name was absent from the original checkout by an existence
    test of the session before use.
B4. Decision of the session: D's hypothesis `u < v` stays in the statement, as the commission prescribes it, and
    is named `_huv` in the source because the proof does not use it.

C1. The session's conformance file (`orchestrator_checks/` in the evidence): {nl(cf)} lines, sha256
    {sha(cf)}; written by the session from its own fixed
    targets (file time {mt(cf)}, before the subagent's first hand-back, which is stamped
    2026-12-13T00:44:17Z) and not changed afterwards; it imports the two new modules and
    `PlateauNorthEdgeHistory.GapThreeCriterion`. Compiled by the session with the pinned Lean twice: on the bytes
    of the subagent's first hand-back ({mt(o1)}) and on the final bytes ({mt(o2)});
    each time exit 0, empty standard error, no line containing "error" or "warning"; the two outputs are identical
    ({nl(o2)} lines, sha256 {sha(o2)}). Its {len(ex)} examples, by the line
    each begins at:
      19, 34, 50, 66   the exact four types: each fixed proposition, cut from the targets file by script, is
                       closed by the bare theorem (`@name`), which Lean accepts only if the theorem's type is
                       definitionally equal to that proposition (item C2 compares the printed statements);
      73               B and C applied with the three clauses of Last(k) given as three separate hypotheses;
      85               from C twice: any two sides of c carry the same label at the return u;
      96               from C: two last-visit indices k, k' satisfy natParity (k + 1) = natParity (k' + 1);
      109              the first contract proposition: ONE k is taken from A; B and C are applied to that k; the
                       value of A is kept; and with F2 (`topRight_cell_visit_iff_north_history_odd_of_gap_three`)
                       the visit of F2 holds if and only if k % 2 = 0;
      147              the same equivalence for EVERY last-visit index k, through C at the south side, the second
                       conjunct of F1 (`topRight_cell_even_and_south_history_eq_north_history`) and F2;
      170              the second contract proposition: `returnMask u v x ↔ ∃ s, labelDifference u v ⟨x, s⟩ = 1`,
                       from D, `labelDifference_admissible`, its field `arc_constant`, and `arcEntry_mem`,
                       `arcEntry_entry`, `entry_iff_pair` to pass from an arbitrary side to its entry
                       representative;
      203              D read as an implication between the two entry sides;
      215, 221         scope: D at ρ = 0, and D with a slide hypothesis or its negation present and unused.
    Lines {chk[0]} to {chk[-1]}: `#check @` of the four theorems; lines {pax[0]} to {pax[-1]}: `#print axioms` of the four, each
    answering `[propext, Classical.choice, Quot.sound]`. Every item of this file is an `example` (or a print
    command) in a file OUTSIDE the library; none is a declaration of the repository.
C2. The printed statements against the fixed targets (the session's script): the four signature blocks of the
    driver's expected statements file equal, after the stated normalisation, the four statements that Lean prints
    for the session's fixed propositions: 4 of 4.
C3. The inventories. The session's (from the fresh objects of the isolated snapshot of its nanoda chain, run of
    record) and the subagent's (its own Lean command, rerun after the documentation correction): 33 kernel names
    each, the same set, the same kind, defining module and private flag for each. By module and kind of name:
    LastVisit {parts[('LastVisit','public','declared')]} public declared, {parts[('LastVisit','private','declared')]} private declared, {parts[('LastVisit','private','generated')]} private generated; SupportArcs {parts[('SupportArcs','public','declared')]} public declared, {parts[('SupportArcs','private','declared')]} private declared, {parts[('SupportArcs','private','generated')]}
    private generated; all theorems; no public generated constant. The subagent's dependency lists, as its lines
    give them: {deps}. The rows of the
    driver's declarations table (development run; byte-identical in development run 2) against the session's
    inventory: 0 differing.
C4. The two private helpers proved again in `SupportArcs.lean` (the session's line-by-line comparison,
    {rh_t}): `history_label_succ`, its lines {h1[0]} to {h1[1]} ({h1[2]} lines), identical line by
    line to lines {h1[3]} to {h1[4]} of `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean`;
    `onGamma_succ_xor_succ_succ`, its lines {h2[0]} to {h2[1]} ({h2[2]} lines), identical line by line to lines {h2[3]} to {h2[4]} of
    that file. The commission cites the second as "ShortestGap.lean:303–338"; the helper ends at line {h2[4]}. The
    module's documentation names both figures (the subagent's correction of Phase 2, two comment places; the
    session's diff of that correction shows those two hunks and nothing else).
C5. The driver against its model `scripts/plateau_north_edge_history/` (the session's comparison after undoing the
    renames; hunks left per file: {', '.join('%s %s' % (k, v) for k, v in hunks.items())}): each remaining
    hunk is a count word (two to four), the tuple or list of target names, the description sentences, the added
    `#check` lines, the header, the "taken unchanged from" line of `KernelAudit.lean`, or the new expected
    statements. The description sentences in the shell driver's header and in line 4 of `TheoremStatements.lean`
    were then replaced (Phase 2d): the wording that the Phase 2 brief prescribed was wrong about D (the session's
    failure 19), its first two corrected wordings were stopped by the subagent's adversarial readings before any
    edit (failures 21 and 22), and the third corrected wording was applied. The two files as frozen equal the
    compared ones with exactly those lines replaced (the session's check of 2026-12-13 01:27 GMT).

D.  THE EXPORTER AND NANODA CHECK. Standing: run by the session, which also fixed the statements and directed the
    work; nanoda is a checker independent of Lean's kernel in implementation, fed by a separate exporter; the
    check is not independent of the session, of Lean's elaborator or of the exporter. It covers the constants of
    the two new modules and their dependency closure and nothing else.
D1. Who and when: the session, one process at a time, each under `nice -n 19`, in a workspace outside the
    repository. The chain of eight steps ran TWICE: a development run {ND['start']} to {ND['end'][11:]}
    on the bytes of the subagent's first hand-back, and THE RUN OF RECORD {NR['start']} to {NR['end'][11:]}
    on the final bytes. Between the two the subagent changed two documentation citations in `SupportArcs.lean`
    (comments); the two runs' exports have the same sha256. Each run lay between a hand-back call of the
    subagent and the session's next message to it (hand-back calls stamped 2026-12-13T00:44:17Z and
    2026-12-13T01:09:52Z in the session's copy of the subagent's record; the session's next messages
    2026-12-13T00:51:38Z and 2026-12-13T01:15:46Z); the subagent takes no step in such an interval.
D2. Result of the run of record: nanoda `Checked {NR['checked']} declarations with no errors`, exit 0, {NR['stderr']} bytes on standard
    error. Read-back with the reviewed comparator: `{NR['readback']}`
D3. What was checked: the complete dependency closure of the {NR['inv'][0]} constants that the two modules define (all safe
    theorems; {NR['inv'][2]} with private names; {NR['inv'][3]} partial helpers). {c(NR['checked'])} declarations: by defining module {json.dumps(bd)};
    by kind {json.dumps(S['kinds'])}. Axioms in the export: {', '.join(sorted(S['axioms']))}, and no other (the
    policy admits exactly these). {S['outside_selected_closure']} declarations outside the selected closure; {S['missing_dependencies']} missing dependencies.
    Closure of each public theorem:
{closrows}
D4. Controls with the same binary and policy: the reviewed audit's valid fixture accepted (exit 0); its ill-typed
    fixture rejected (exit 101); its forbidden-axiom fixture rejected (exit 1).
D5. A rejected proof-body mutation for each public target: in each, one record of the export is changed (the
    theorem gets its own statement expression as its body; one line of {c(S['lines'])} differs, in the body index only):
{mutrows}
    The unmutated export's sha256 was the same after each.
D6. Correspondence. Sources: an isolated snapshot of {NR['mods'][0]} source files (the two new modules and their import closure
    inside `TurmiteLean`), {NR['built'][0]} modules compiled afresh; by the session's check ({sv_t}) 191 of 191
    snapshot files equal the worktree's files, 189 are tracked at {BASE[:8]} and equal their baseline blobs, and
    the other 2 are the two new modules. One closed module lies in the import closure ({NR['closed']});
    it is compiled as a dependency and none of its content is displayed. Export: {c(S['bytes'])} bytes, {c(S['lines'])} lines,
    sha256 {NR['export'][1]} (not committed). Tools: lean4export
    {NR['tools'][0][1]}, nanoda
    {NR['tools'][1][1]}, lean
    {NR['tools'][2][1]}: each equals the committed manifest of
    the reviewed audit (`docs/m6_nanoda_audit_record_evidence/`), before and after the run.
D7. Not checked by it: nothing outside that closure; no executable behaviour; the conformance examples (they are
    elaborated by Lean only); whether any pair with the theorems' hypotheses exists. No stage, lap, walk or
    footprint is computed anywhere in the chain.

E1. The subagent's controls of Phase 2 (its results file, tabulated by the session's script): {ct_rows[0]} rows, {ct_rows[1]} distinct
    names; by program {ct_rows[2]}; by exit status {ct_exit}.
E2. Against the outcomes the session had fixed in its brief: {ct_n[0]} rows with the fixed exit status and rule, {ct_n[1]} not
    as fixed, {ct_n[2]} that the brief let pass either way (the four source scans with one target made private, and the
    scan with a target's name declared in the other module: each passes the scan; with one target's signature
    block absent the check rejects by W10, and with its record under a private name by W4 — four rows each, among
    the {ct_n[0]}), and {ct_add} added by the subagent. Rules met at least once among
    the rejected rows: {ct_rules}.
E3. After the last change of the driver (the description comments, Phase 2d) the subagent reran the two shell
    controls (same destination; nested destination): both refused with exit 2 (its second results file, 2 rows).
    The other 54 rows were not rerun: they exercise `check_outputs.py` on prepared inputs, and neither that
    program, nor `KernelAudit.lean`, nor the expected statements changed (a decision of the session). A limit
    shown by the added control C23: the checker's rule W9 accepts a PUBLIC generated constant under a target; the
    two modules have none (item C3).
"""
assert '{' not in txt.replace(json.dumps(bd), '').replace(json.dumps(S['kinds']), '').replace(deps, '').replace(ct_rows[2], '').replace(ct_exit, '')
open(out, 'w', encoding='utf-8').write(txt)
print(txt)
