#!/usr/bin/env python3
"""Orchestrator (neh): write the Phase 1b brief (three documentation edits in the two new modules, then the rebuilds).
The edits are held here once; the script asserts that each old string occurs exactly once in its module as it is
now, simulates the edits in memory, prints the simulated line counts, byte counts and sha256, and writes the brief
with the same strings. Reads the two modules and my copies of them; writes only the brief (which must not exist) and
the two simulated files (which must not exist).
usage: python3 -I make_brief_phase1b_neh.py <output brief> <output dir for the simulated files>"""
import hashlib, os, sys

out, simdir = sys.argv[1], sys.argv[2]
assert not os.path.exists(out), out
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
MOD = 'TurmiteLean/Highways/PlateauNorthEdgeHistory/'
EDITS = [
    ('E1', 'ColumnHistory.lean',
     'a paper deduction there): until this module nothing of (F1) was kernel-checked.',
     'a paper deduction there; (F1) is stated at its line 126).'),
    ('E2', 'GapThreeCriterion.lean',
     'a paper deduction there): until this module nothing of (F2) was kernel-checked.',
     'a paper deduction there; (F2) is stated at its line 127).'),
    ('E3', 'GapThreeCriterion.lean',
     'The exclusion step of (d) follows its lines 400 to 408.',
     'The interval step of (d), which keeps qS off the origin\n'
     'curves of all the laps u, …, r + 1, follows its lines 400 to 408 (in the same private proof).'),
]
texts = {}
for f in ('ColumnHistory.lean', 'GapThreeCriterion.lean'):
    texts[f] = open(REPO + MOD + f, encoding='utf-8').read()
before = {f: (t.count('\n'), len(t.encode()), hashlib.sha256(t.encode()).hexdigest()) for f, t in texts.items()}
maxlen = {f: max(len(l) for l in t.split('\n')) for f, t in texts.items()}
for tag, f, old, new in EDITS:
    assert texts[f].count(old) == 1, (tag, texts[f].count(old))
    texts[f] = texts[f].replace(old, new)
after = {f: (t.count('\n'), len(t.encode()), hashlib.sha256(t.encode()).hexdigest()) for f, t in texts.items()}
for f in texts:
    print('%s: now %d lines, %d bytes, sha256 %s | longest line %d' % ((f,) + before[f] + (maxlen[f],)))
    print('%s: simulated %d lines, %d bytes, sha256 %s | longest line %d' % ((f,) + after[f] + (max(len(l) for l in texts[f].split('\n')),)))
    p = os.path.join(simdir, f + '.simulated')
    assert not os.path.exists(p), p
    open(p, 'w', encoding='utf-8').write(texts[f])

def fence(s):
    return '```\n' + s + '\n```'

B = []
B.append('''# Phase 1b (neh): three documentation edits in the two modules, then the rebuilds

From the orchestrating session, 2026-12-10. Rules 1 to 16 of
`/private/tmp/claude-501/s/287161708042/scratchpad/neh_inputs_open/brief_neh.md` stay in force, with its paths
(`A = /private/tmp/claude-501/s/287161708042/scratchpad/neh`). This phase changes documentation text only; no
proof, statement, import or name changes. Nothing is staged or committed in this phase.

## What I checked after your hand-back 1

Each item is from an output of my own; the times are GMT on 2026-12-10.

- My state check at 23:01:58: HEAD is the baseline on the new branch; 19 status entries (the author's 17, the
  verbatim record, the new module directory); nothing staged; the 11,732 tracked files, the 10,980 archive files
  and the author's 1,514 untracked files are unchanged.
- My own contract file (examples of my own in the commission's notation, the two fixed statements, `#check` with
  and without `pp.proofs`, `#print axioms`) elaborated against your two modules with exit 0 at 23:02:37, with no
  error and no warning; the four printed types equal the printed targets; both dependency lists are
  [propext, Classical.choice, Quot.sound].
- My exporter-and-nanoda chain, on an isolated snapshot of the two modules as you handed them back
  (ColumnHistory.lean sha256 @@CH_BEFORE@@, GapThreeCriterion.lean sha256 @@GT_BEFORE@@), ran from 23:02:53 to
  23:05:35: 196 modules built; 18 constants defined by the two modules, all theorems; nanoda checked 3,698
  declarations with no errors; the read-back matched 3,698 records; the three fixture controls and the two
  proof-body mutations ended with the expected exits. I run it again on the final sources after this phase.
- Your inventory (18 names) and mine hold the same names, each with the same kind and defining module.
- `topRight_cell_unique` and `topRight_cell_one_departure` in ColumnHistory.lean are textually identical to
  SouthSide.lean lines 89 to 98 and 101 to 118.
- Of the two paragraphs "Inherited, not reproved", 26 and 33 library names: each is declared in the file of the
  module named for it.
- My script audits of a copy of your record agree with your hand-back's counts: one message with two tool calls,
  no command with a relative repository path, no second `cd`, no compaction mark.

I read both modules in full. I have no remark on a statement or a proof. Your conduct entries (1) to (5) and your
failures F1 to F8 are noted; the report will list them by party.

## The three edits

E1 and E2 remove a clause that D3 of my own brief prescribed. That clause is MY error: "nothing of (F1)" and
"nothing of (F2)" claim more than anybody established (ingredients of both were kernel-checked before: the two
helpers proved again here, the column identity, the three gap-three theorems). The replacement says only what the
audit's lines show: (F1) is its line 126 and (F2) its line 127. E3 corrects a description: lines 400 to 408 of
ShortestGap.lean are the step that keeps `q` off the origin curves for every `m < ρ + 2` (its `hoffq`), which USES
the exclusion of the lap u + ρ + 1; they are not that exclusion itself. They lie in the same private theorem as
lines 411 to 415 (`onGamma_succ_of_shares`).

If you find one of the three new wordings wrong against the sources, do NOT apply that edit: say which, and why,
in the hand-back, and apply the others.
''')
for tag, f, old, new in EDITS:
    B.append('**%s** in `%s%s%s`. Replace (one occurrence)\n\n%s\n\nby\n\n%s\n' % (tag, REPO, MOD, f, fence(old), fence(new)))
B.append('''With all three applied I expect, from a simulation in memory: ColumnHistory.lean @@CH_L@@ lines, @@CH_B@@ bytes,
sha256 @@CH_AFTER@@; GapThreeCriterion.lean @@GT_L@@ lines, @@GT_B@@ bytes, sha256 @@GT_AFTER@@.

## Steps

1. Apply the edits with the Edit tool, ONE edit per message, nothing else in that message. Change nothing else in
   either file.
2. `wc -l`, `wc -c` and `shasum -a 256` of both files; compare with the expected values above and say whether each
   is equal.
3. Rebuild serially, one process at a time, each output under a NEW name in `A`:
   `lake build TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory`, then
   `lake build TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion`, then `lake env lean` on each of the
   two files, then `lake env lean A/conform.lean` (absolute path) and `lake env lean A/inventory.lean`, then your
   scan of both modules. No other Lean or Lake run.
4. The state check of step 8 of the first brief: status (19 lines expected), `diff --stat`, the staged list, and
   `shasum -a 256 -c` against your baseline list.

## Hand-back 1b

First line exactly `PHASE 1B COMPLETE: documentation edits applied; both modules rebuilt; nothing staged`, or
`STOPPED: ...` with the reason. Then, briefly: which edits you applied and which you did not (with the reason); per
file the lines, bytes and sha256, and whether they equal the expected values; for each build and each Lean run the
exit status, the last line and the number of lines matching "warning" or "error"; the two `#print axioms` lines;
the inventory total and its count per module; the scan result; the state check's four results; every failure,
rerun, rule breach and harness display since your hand-back 1, each from your logs.

After this hand-back the two modules are FROZEN: the next phase (the focused driver) records their digests.
''')
t = '\n'.join(B)
rep = {'@@CH_BEFORE@@': before['ColumnHistory.lean'][2], '@@GT_BEFORE@@': before['GapThreeCriterion.lean'][2],
       '@@CH_L@@': str(after['ColumnHistory.lean'][0]), '@@CH_B@@': '{:,}'.format(after['ColumnHistory.lean'][1]),
       '@@CH_AFTER@@': after['ColumnHistory.lean'][2],
       '@@GT_L@@': str(after['GapThreeCriterion.lean'][0]), '@@GT_B@@': '{:,}'.format(after['GapThreeCriterion.lean'][1]),
       '@@GT_AFTER@@': after['GapThreeCriterion.lean'][2]}
for k, v in rep.items():
    assert t.count(k) == 1, k
    t = t.replace(k, v)
assert '@@' not in t
open(out, 'w', encoding='utf-8').write(t)
print('written %s: %d lines, %d bytes, sha256 %s | longest line %d' % (out, t.count('\n'), len(t.encode()), hashlib.sha256(t.encode()).hexdigest(), max(len(l) for l in t.split('\n'))))
