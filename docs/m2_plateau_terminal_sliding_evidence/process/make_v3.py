#!/usr/bin/env python3
"""Orchestrator (plateau terminal sliding): make the THIRD versions of the session's three texts from the second by
exact replacements, each of which must apply exactly once; then re-wrap, without a change of words, the blocks of the
two READMEs that the replacements of the second and third versions left badly wrapped; and write the diff.
usage: python3 -I make_v3.py     (reads SP/pts_final/v2, writes SP/pts_final/v3, which must not exist)
Each replacement names what it answers: a finding of the subagent's second reading (P2-1 to P2-4), a wrap defect, or
a change of the placement plan made after the second versions."""
import difflib, os, re, subprocess, sys

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
V2, V3 = SP + '/pts_final/v2', SP + '/pts_final/v3'
REWRAP = SP + '/review_pts/rewrap.py'
assert not os.path.exists(V3)

E = [  # evidence_README.md
 ('P2-1', """  step-8 check and the relative-path breach of the second phase, and its first line names a wider scope ("up to and
  including Phase 2"). `process/failures_and_reruns_addendum.txt` continues it from there and corrects that line.""",
  """  step-8 check and the relative-path breach of the second phase, and its first sentence (lines 1–2) names a wider scope ("up to and
  including Phase 2"). `process/failures_and_reruns_addendum.txt` continues it from there and corrects that sentence."""),
 ('plan: nothing of the subagent is placed from the session\'s staging tree any more',
  """- `process/` — the session's own files, except where named as the subagent's: the commit message; a snapshot of the""",
  """- `process/` — the session's own files: the commit message; a snapshot of the"""),
 ('plan: the message that starts the last phase is sent after the staging tree is built',
  """  that started the subagent and its later phases; the baseline and check scripts and the baseline script's output;""",
  """  that started the subagent and its phases before the last; the baseline and check scripts and the baseline script's output;"""),
 ('plan: the report\'s versions are placed by the subagent, all under process/report_versions/',
  """  and the second versions of the session's three texts, with the lists of changes. The report draft and the list of
  changes from the draft to the report, kept under `process/report_versions/`, are the subagent's files.""",
  """  and the second versions of the session's three texts, with the lists of changes."""),
 ('wording: one of the three is a generated file, not an output',
  """(`process/review_of_session_texts_*.txt`); three outputs of its first phase that were not placed with the others""",
  """(`process/review_of_session_texts_*.txt`); three files of its first phase that were not placed with the others"""),
 ('plan: the report has three versions; all of them, with their tools, are the subagent\'s files',
  """`verifier_runs.txt`, the record of the docstring correction of step 0a, and its baseline hash check); the generator,
the template and the tag checker of the report with their outputs (`process/report_versions/`) and the other
scripts and outputs of its third and fourth phases (`process/subagent_phase3/`, `process/subagent_phase4/`);""",
  """`verifier_runs.txt`, the record of the docstring correction of step 0a, and its baseline hash check); the three
versions of the report as it made them, the third being the report, with their generators, templates and tag
checkers, the outputs of these, the lists of changes and the superseded runs of the draft
(`process/report_versions/`); the other scripts and outputs of its third phase (`process/subagent_phase3/`);"""),
]
E_WRAP = ['that sentence.', 'by exact replacements; the staging script', 'with its generator;', 'its script audits of the',
          'whole file). Copying and', 'three files of its first phase']

N = [  # nanoda_README.md
 ('P2-2', """scripts only the comparator `scripts/Compare.lean` was run (unmodified, in place); its other ten scripts were
hash-checked against the committed manifest and not run. The two reviewed executables and the comparator were""",
  """scripts only the comparator `scripts/Compare.lean` was run (unmodified, in place); its other ten scripts were
hash-checked against the committed manifests and not run (the label "read as models" in `step_outputs/s01_output.txt`
comes from the earlier driver; in this check those scripts were hashed, not displayed). The two reviewed executables
and the comparator were"""),
]
N_WRAP = ['hash-checked against the committed manifests']

C = [  # commit_message.txt
 ('P2-3', """session's texts, and ran it; it wrote the scripts in the evidence
folder and generated with them the correspondence table and its other
files there (the dry-run outputs are Lean's), and wrote the report.
The orchestrating session (Claude Fable 5.2) fixed the target""",
  """session's texts, and ran it; it wrote the scripts in the evidence
folder and phase1/inventory.lean.txt, and made the correspondence
table and its other files there with those scripts or, for
phase1/build_outputs.txt, an inline command (the dry-run, conformance
and inventory outputs are Lean's), and wrote the report. The
orchestrating session (Claude Fable 5.2) fixed the target"""),
 ('wrap defect of the second version (words unchanged)', """session's run records. The attribution line below is the formula that
the earlier
commits of this series carry, kept verbatim; where it and this
paragraph differ, this paragraph says who wrote what.""",
  """session's run records. The attribution line below is the formula that
the earlier commits of this series carry, kept verbatim; where it and
this paragraph differ, this paragraph says who wrote what."""),
]

os.makedirs(V3)
log = []
for name, reps, wrap in (('evidence_README.md', E, E_WRAP), ('nanoda_README.md', N, N_WRAP), ('commit_message.txt', C, [])):
    t = open(V2 + '/' + name, encoding='utf-8').read()
    for tag, old, new in reps:
        assert t.count(old) == 1, (name, tag, t.count(old))
        t = t.replace(old, new)
    out = V3 + '/' + name
    open(out, 'w', encoding='utf-8').write(t)
    if wrap:
        lines = t.split('\n')
        nums = []
        for a in wrap:
            hits = [i + 1 for i, l in enumerate(lines) if a in l]
            assert len(hits) == 1, (name, a, hits)
            nums.append(str(hits[0]))
        r = subprocess.run([sys.executable, '-I', REWRAP, out, '120', *nums], capture_output=True, text=True, check=True)
        print('   ' + r.stdout.strip())
        t2 = open(out, encoding='utf-8').read()
        assert re.sub(r'\s+', ' ', t) == re.sub(r'\s+', ' ', t2), 'the re-wrap changed words'
        t = t2
    a = open(V2 + '/' + name, encoding='utf-8').read().splitlines(keepends=True)
    d = list(difflib.unified_diff(a, t.splitlines(keepends=True), 'v2/' + name, 'v3/' + name, n=0))
    log.append('===== %s: %d replacement(s): %s%s =====\n' % (
        name, len(reps), '; '.join(r[0] for r in reps), ('; then %d block(s) re-wrapped without a change of words' % len(wrap)) if wrap else ''))
    log.extend(d)
    width = 72 if name.endswith('.txt') else 120
    over = [i + 1 for i, l in enumerate(t.split('\n')) if len(l) > width and not l.startswith('Attribution:')]
    print('%-22s %d replacements | lines over the width %d: %s | ends with one line break: %s' % (name, len(reps), width, over, t.endswith('\n') and not t.endswith('\n\n')))
open(V3 + '/changes_v2_to_v3.txt', 'w', encoding='utf-8').write(''.join(log))
print('written:', sorted(os.listdir(V3)))
