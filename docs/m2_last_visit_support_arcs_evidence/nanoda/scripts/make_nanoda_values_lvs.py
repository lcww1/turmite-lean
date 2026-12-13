#!/usr/bin/env python3
"""Orchestrator (lvs): write the values file of make_nanoda_readme_lvs.py. Each sentence is built from files read
here and asserted against them: the two captured chain outputs (START and END lines), the session's copy of the
subagent's record (the stamps of its hand-back calls and of its tool calls), the list of the session's own messages
(send_stamps_all_P4.txt), the two inventory comparison outputs, the two snapshots of the two modules, and the two
outputs of snapshot_vs_worktree_lvs.py (after the run of record; before staging). Text only; starts one `diff`.
usage: python3 -I make_nanoda_values_lvs.py <copy of the subagent's record> <snapshot check output before staging> <out (must not exist)>"""
import json, os, re, subprocess, sys
T, snap2, out = sys.argv[1:4]
assert not os.path.exists(out)
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'; R = SP + 'review_lvs/'
rd = lambda p: open(p, encoding='utf-8').read()
def se(p):
    t = rd(p); return re.search(r'^START (.*)$', t, re.M).group(1), re.search(r'^END (.*)$', t, re.M).group(1)
(ds, de), (rs, re_) = se(R + 'nanoda_run_dev.txt'), se(R + 'nanoda_run_record.txt')
calls, hb = [], []
for line in open(T, encoding='utf-8'):
    try: r = json.loads(line)
    except Exception: continue
    if r.get('type') == 'assistant':
        for c in (r.get('message') or {}).get('content') or []:
            if isinstance(c, dict) and c.get('type') == 'tool_use':
                calls.append(r.get('timestamp') or '')
                if c.get('name') not in ('Bash', 'Read', 'Edit', 'Write'): hb.append(r.get('timestamp') or '')
sent = [l.split(' ')[0] for l in rd(R + 'send_stamps_all_P4.txt').split('\n') if ' SendMessage ' in l]
gmt = lambda iso: iso[:10] + ' ' + iso[11:19]          # an ISO stamp (UTC) as the chain outputs write times
def window(h, start, end):
    nxt = min(s for s in sent if s > h)
    assert gmt(h) < start[:19] and end[:19] < gmt(nxt), (h, start, end, nxt)
    assert not [c for c in calls if h < c < nxt], 'the subagent made a call in the window'
    return h, nxt                                   # the stamps as the records give them, to the millisecond
h1, n1 = window(hb[0], ds, de); h2, n2 = window(hb[1], rs, re_)
M = 'TurmiteLean/Highways/PlateauLastVisitSupportArcs/'
a, b = SP + 'lvs_nanoda/snapshot/' + M, SP + 'lvs_nanoda_record/snapshot/' + M
assert open(a + 'LastVisit.lean', 'rb').read() == open(b + 'LastVisit.lean', 'rb').read()
d = subprocess.run(['/usr/bin/diff', a + 'SupportArcs.lean', b + 'SupportArcs.lean'], capture_output=True, text=True).stdout
hunks = re.findall(r'^(\d+)(?:,(\d+))?c(\d+)(?:,(\d+))?$', d, re.M)
assert len(hunks) == 2 and not re.search(r'^\d+(,\d+)?[ad]\d+', d, re.M), hunks
src = rd(b + 'SupportArcs.lean').split('\n'); depth = 0; inside = {}; start = {}
cur = None
for i, l in enumerate(src, 1):
    o, c = l.count('/-'), l.count('-/')
    if depth == 0 and o: cur = i
    inside[i] = depth > 0 or o > 0; start[i] = cur
    depth += o - c
first, second = int(hunks[0][2]), int(hunks[1][2])
assert inside[first] and inside[int(hunks[0][3] or first)] and src[start[first] - 1].startswith('/-!') and start[first] < 10
assert inside[second] and src[second - 1].startswith('/-- ') and src[second - 1].rstrip().endswith('-/') and hunks[1][3] == ''
def inv(p, sub):
    t = rd(R + p)
    assert 'session chain: 33 kernel names | subagent inventory: 33 CONSTANT blocks' in t and sub in t
    assert "same set of kernel names: True | only the session's 0 | only the subagent's 0" in t
    assert 'same kind 33 | same defining module 33' in t
    rows = re.findall(r'^\s+(LastVisit|SupportArcs)\s+thm\s+(private|public)\s+(declared|generated)\s+(\d+)$', t, re.M)
    return {(m, v, k): int(n) for m, v, k, n in rows}, re.search(r'^%s: (\d+) bytes, sha256 ([0-9a-f]{64})$' % re.escape(sub), t, re.M).groups()
r1, s1 = inv('inventory_compare_output_handback_1.txt', 'lvs/inventory_out_2.txt')
r2, s2 = inv('inventory_compare_output_record.txt', 'lvs/inventory_out_3.txt')
assert r1 == r2 and s1 == s2 and sum(r2.values()) == 33
g = lambda m, v, k: r2[(m, v, k)]
def snap(p):
    t = rd(p)
    m = re.search(r'^time (\S+ \S+ GMT) \| workspace lvs_nanoda_record\nsnapshot manifest lines: (\d+) \| snapshot files with the manifest digest: (\d+) \| equal to the worktree file now: (\d+)\ntracked at a3d09ee7: (\d+), of them equal to the baseline blob: (\d+) \| not tracked at the baseline: (\d+)\n', t)
    new = re.findall(r'^   not tracked at the baseline: (\S+)  sha256 [0-9a-f]{64}$', t, re.M)
    return m.group(1), tuple(int(x) for x in m.groups()[1:]), new
t1, f1, new1 = snap(R + 'snapshot_vs_worktree_output.txt'); t2, f2, new2 = snap(snap2)
assert f1 == f2 and f1[0] == f1[1] == f1[2] and f1[3] == f1[4] and f1[3] + f1[5] == f1[0] and f1[5] == 2, (f1, f2)
assert new1 == new2 == [M + 'LastVisit.lean', M + 'SupportArcs.lean'] and t1 < t2 and re_ < t1
V = [
 '# Values for make_nanoda_readme_lvs.py, written by make_nanoda_values_lvs.py (each sentence asserted against the files it names).',
 "IDLE_DEV = The development run lay between the subagent's first hand-back call (stamped %s in the session's copy of the subagent's record) and the session's next message to it (%s)." % (h1, n1),
 "IDLE_REC = The run of record lay between the subagent's second hand-back call (%s) and the session's next message to it (%s). That copy holds no tool call of the subagent between either pair of stamps." % (h2, n2),
 "BETWEEN = Between the two runs the subagent corrected two documentation citations in `SupportArcs.lean`: the session's diff of the two snapshots of that file shows two changed hunks and no added or deleted one, both inside comments (lines %s to %s of the module's opening documentation block; the one-line documentation comment at line %s); `LastVisit.lean` is byte-identical in the two snapshots." % (hunks[0][2], hunks[0][3], hunks[1][2]),
 "INV_HB1 = On the bytes of the subagent's first hand-back, the development run's inventory and the subagent's own (`../subagent/phase1/inventory_out_2.txt`) hold 33 kernel names each: the same set, with the same kind and the same defining module for each of the 33 (`step_outputs/inventory_compare_output_handback_1.txt`).",
 "INV_REC = On the final bytes, the run of record's inventory and the subagent's own inventory rerun after its documentation correction (`../subagent/phase2/inventory_out_3.txt`, of the same size and sha256 as `../subagent/phase1/inventory_out_2.txt`) hold 33 kernel names each: the same set, with the same kind and the same defining module for each of the 33 (`step_outputs/inventory_compare_output_record.txt`). By module and kind of name: `LastVisit` %d public declared, %d private declared, %d private generated; `SupportArcs` %d public declared, %d private declared, %d private generated." % (
     g('LastVisit', 'public', 'declared'), g('LastVisit', 'private', 'declared'), g('LastVisit', 'private', 'generated'),
     g('SupportArcs', 'public', 'declared'), g('SupportArcs', 'private', 'declared'), g('SupportArcs', 'private', 'generated')),
 "SNAPSHOT_CHECK = The session ran its comparison of the snapshot with the worktree (`scripts/snapshot_vs_worktree_lvs.py`) several times. Two of its outputs are kept here: the one taken after the run of record (%s, `step_outputs/snapshot_vs_worktree_output_after_the_run_of_record.txt`) and the last one, taken before the files of this milestone were last staged for placement (%s, `step_outputs/snapshot_vs_worktree_output_before_staging.txt`). In both: %d manifest lines, %d snapshot files with the manifest's digest, %d equal to the worktree's file of the same path; %d of the paths are tracked at the baseline commit and each of the %d equals its blob there; the %d others are the two new modules." % (
     t1, t2, f1[0], f1[1], f1[2], f1[3], f1[4], f1[5]),
]
open(out, 'w', encoding='utf-8').write('\n'.join(V) + '\n')
print('values written: %d keys | windows %s..%s and %s..%s | hunks %s | snapshot checks %s and %s' % (len(V) - 1, h1, n1, h2, n2, hunks, t1, t2))
