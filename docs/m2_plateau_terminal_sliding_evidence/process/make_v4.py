#!/usr/bin/env python3
"""Orchestrator (plateau terminal sliding): make the FOURTH versions of the evidence README and of the commit message
from the third by exact replacements, each of which must apply exactly once; re-wrap the two changed blocks of the
README without a change of words; write the diff. The nanoda README has no fourth version (its third stands).
usage: python3 -I make_v4.py     (reads SP/pts_final/v3, writes SP/pts_final/v4, which must not exist)
P3-1 and P3-2 are the two findings of the subagent's third reading; the third replacement follows from them (a
third version of the texts is now kept beside the first and the second)."""
import difflib, os, re, subprocess, sys

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
V3, V4 = SP + '/pts_final/v3', SP + '/pts_final/v4'
REWRAP = SP + '/review_pts/rewrap.py'
assert not os.path.exists(V4)

E = [
 ('P3-2', """the report, with their generators, templates and tag checkers, the outputs of these, the lists of changes and the
superseded runs of the draft""",
  """the report, with their generators and tag checkers, the templates of the first two, the outputs of these, the lists of changes and the
superseded runs of the draft"""),
 ('a third version of the texts is now kept too', """  the report, with the checker; the first and the second versions of the session's three texts, with the lists of
  changes.""",
  """  the report, with the checker; the first, the second and the third versions of the session's three texts, with the lists of
  changes."""),
]
E_WRAP = ['the templates of the first two', 'the first, the second and the third versions']
C = [
 ('P3-1', """session's texts, and ran it; it wrote the scripts in the evidence
folder and phase1/inventory.lean.txt, and made the correspondence
table and its other files there with those scripts or, for
phase1/build_outputs.txt, an inline command (the dry-run, conformance
and inventory outputs are Lean's), and wrote the report. The
orchestrating session (Claude Fable 5.2) fixed the target""",
  """session's texts, and ran it; it wrote its files in the evidence
folder or made them with its own scripts and commands (the dry-run,
conformance and inventory outputs are Lean's), and wrote the report.
The orchestrating session (Claude Fable 5.2) fixed the target"""),
]

os.makedirs(V4)
log = []
for name, reps, wrap in (('evidence_README.md', E, E_WRAP), ('commit_message.txt', C, [])):
    t = open(V3 + '/' + name, encoding='utf-8').read()
    for tag, old, new in reps:
        assert t.count(old) == 1, (name, tag, t.count(old))
        t = t.replace(old, new)
    out = V4 + '/' + name
    open(out, 'w', encoding='utf-8').write(t)
    if wrap:
        lines = t.split('\n'); nums = []
        for a in wrap:
            hits = [i + 1 for i, l in enumerate(lines) if a in l]
            assert len(hits) == 1, (name, a, hits)
            nums.append(str(hits[0]))
        r = subprocess.run([sys.executable, '-I', REWRAP, out, '120', *nums], capture_output=True, text=True, check=True)
        print('   ' + r.stdout.strip())
        t2 = open(out, encoding='utf-8').read()
        assert re.sub(r'\s+', ' ', t) == re.sub(r'\s+', ' ', t2), 'the re-wrap changed words'
        t = t2
    a = open(V3 + '/' + name, encoding='utf-8').read().splitlines(keepends=True)
    log.append('===== %s: %d replacement(s): %s%s =====\n' % (name, len(reps), '; '.join(r[0] for r in reps),
               ('; then %d block(s) re-wrapped without a change of words' % len(wrap)) if wrap else ''))
    log.extend(difflib.unified_diff(a, t.splitlines(keepends=True), 'v3/' + name, 'v4/' + name, n=0))
    width = 72 if name.endswith('.txt') else 120
    print('%-22s %d replacements | lines over the width %d: %s' % (name, len(reps), width, [i + 1 for i, l in enumerate(t.split('\n')) if len(l) > width and not l.startswith('Attribution:')]))
open(V4 + '/changes_v3_to_v4.txt', 'w', encoding='utf-8').write(''.join(log))
print('written:', sorted(os.listdir(V4)))
