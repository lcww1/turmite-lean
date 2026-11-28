#!/usr/bin/env python3
"""Orchestrator (plateau terminal sliding): make the SECOND versions of the session's three texts from the first by
exact replacements, each of which must apply exactly once, and write the diff of the two versions.
usage: python3 -I make_v2.py     (reads SP/pts_final/v1, writes SP/pts_final/v2, which must not exist)
Each replacement carries the number of the subagent's finding (first reading) that it answers."""
import difflib, os

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
V1, V2 = SP + '/pts_final/v1', SP + '/pts_final/v2'
assert not os.path.exists(V2)

E = [  # evidence_README.md
 ('[4]', """This README was written by the orchestrating session (Claude Fable 5.2); it says what each file is and which party
made it. "The subagent" is the one Claude Opus 5.5 subagent that the session briefed for this milestone.""",
  """This README was written by the orchestrating session (Claude Fable 5.2); it says what the files and folders here are
and which party made them (file by file for the folder's top level and `phase1/`; `nanoda/README.md` for `nanoda/`;
`evidence_inventory.txt` lists every file). "The subagent" is the one Claude Opus 5.5 subagent that the session
briefed for this milestone."""),
 ('[10]', """  refusals on a scratch replica; made the verifier's one run of record; made the identity checks and the
  correspondence table; wrote the report; and read the session's texts before they were placed.""",
  """  refusals on a scratch replica; made the verifier's one run of record; ran its conformance checks, its inventory
  and scans, the dry runs of the new audit and its baseline hash check; made the identity checks and the
  correspondence table; wrote the report; and read the session's texts before they were placed."""),
 ('[5]', """- **Tools.** The thirteen verifier outputs, the build and compile outputs and the nanoda logs are what Lean, Lake, the
  exporter and nanoda printed; no party wrote their text. The sections below say which party ran each tool.""",
  """- **Tools.** The thirteen verifier outputs are what the verifier and Lean wrote; the build and compile outputs in
  `phase1/build_outputs.txt` are what Lake and Lean printed, quoted in full under the subagent's header and headings;
  the nanoda logs hold what Lean, the exporter and nanoda printed, beside run records written by the session's driver
  and the figures of `/usr/bin/time`. The sections below say which party ran each tool."""),
 ('[1]', """- `failures_and_reruns.txt`, `make_failures_and_reruns.py` — failures, reruns, breaches and harness displays up to
  the end of the second phase, by party; `process/failures_and_reruns_addendum.txt` continues it.""",
  """- `failures_and_reruns.txt`, `make_failures_and_reruns.py` — failures, reruns, breaches and harness displays as the
  logs held them when the file was generated (2026-11-27 23:58:35 GMT by the subagent's clock, during step 6 of the
  second phase), by party, with the session's list as it stood at 23:32 GMT. It lacks the subagent's disclosure of its
  step-8 check and the relative-path breach of the second phase, and its first line names a wider scope ("up to and
  including Phase 2"). `process/failures_and_reruns_addendum.txt` continues it from there and corrects that line."""),
 ('[6] [7]', """Added by the subagent after that placement: its readings of the session's texts
(`process/review_of_session_texts_*.txt`); the scripts and outputs of its second phase that were not placed with the
others (`process/subagent_phase2/`: how the three files of `scripts/plateau_terminal_sliding/` were made and
pre-tested, the analysis of the dry runs, the generator of `verifier_runs.txt`, the record of the docstring
correction of step 0a, and its baseline hash check); `process/failures_and_reruns_addendum.txt` with its generator;""",
  """Added by the subagent after that placement: its readings of the session's texts
(`process/review_of_session_texts_*.txt`); three outputs of its first phase that were not placed with the others
(`process/subagent_phase1/`: its second conformance file, in the import context of the fixed-statement file, with its
output, and the comparison of the printed types with that file's); the scripts and outputs of its second phase that
were not placed with the others (`process/subagent_phase2/`: how the three files of
`scripts/plateau_terminal_sliding/` were made and pre-tested, the analysis of the dry runs, the generator of
`verifier_runs.txt`, the record of the docstring correction of step 0a, and its baseline hash check); the generator,
the template and the tag checker of the report with their outputs (`process/report_versions/`) and the other
scripts and outputs of its third and fourth phases (`process/subagent_phase3/`, `process/subagent_phase4/`);
`process/failures_and_reruns_addendum.txt` with its generator;"""),
 ('[8]', """files in the session's hash list, unchanged at each of the session's state checks; 80 of them are archives that the
verifier protects), and the reviews of the earlier milestones that the repository's reports record. Of the earlier
evidence the parties opened, as far as the session knows from its own record, from its script audits of the""",
  """files in the session's hash list, unchanged at each of the session's state checks; 80 of the 103 directories are
archives that the edited verifier protects), and the reviews of the earlier milestones that the repository's reports
record. Of the earlier evidence folders the parties opened, as far as the session knows from its own record, from
its script audits of the"""),
 ('[9]', """`docs/m6_nanoda_audit_record_evidence`, against which the nanoda check pins its tools (the session). Copying and""",
  """`docs/m6_nanoda_audit_record_evidence`, against which the nanoda check pins its tools (the session). Both parties
also read the specification, `docs/m2_plateau_first_contact_report.md` (the session its lines 65–79; the subagent the
whole file). Copying and"""),
 ('process entry (the scripts that made the later versions)', """  the scripts of the session's transcript audits and the audits' outputs; the script that extracted the commission
  from the session record, the header template and the script that composed the record; small scripts with which the
  session read its own record and edited its own texts; the staging script; the session's review of the report""",
  """  the scripts of the session's transcript audits and the audits' outputs; the script that extracted the commission
  from the session record, the header template and the script that composed the record; three small scripts with
  which the session read its own record; the scripts that made the later versions of its three texts from the first
  by exact replacements; the staging script; the session's review of the report"""),
]

N = [  # nanoda_README.md
 ('[11]', """directed the work. It covers what the commission asks for — a check, with the pinned exporter and nanoda, of every new
safe declaration and its complete dependency closure, from an isolated snapshot of the final sources — and nothing
else.""",
  """directed the work. It is the check that the commission asks for: with the pinned exporter and nanoda, every new safe
declaration and its complete dependency closure, from an isolated snapshot of the final sources, with the roots
reconciled with the verifier's audit, the results bound to source and export hashes, the established axiom policy,
and positive and negative controls. It checks no declaration outside that closure."""),
 ('[12]', """  record, this check uses only the committed manifests named under "Method", against which it pins the two
  executables, the comparator and the three fixtures.""",
  """  record, this check uses only the committed manifests named under "Method", against which it pins three executables
  (lean4export, nanoda_bin and the pinned `lean`), the eleven reviewed scripts (the comparator among them) and the
  three fixtures."""),
 ('[2] [3]', """driver of the previous Lean milestone, which the session still had in its scratch folder; the reviewed audit's own
scripts were not run. The two reviewed executables and the comparator were executed in place from the author's review
directory `…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/` and are pinned against the manifests COMMITTED in
this repository (`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`): lean4export
`17da1e16…`, nanoda_bin `44ec7b3f…`, the pinned `lean` `1b370cfc…`, `scripts/Compare.lean` `63a85ba0…`, the three
control fixtures; checked before the run and again after step 6 (`manifests/tools.sha256`). No toolchain or
dependency was updated.""",
  """driver of the previous Lean milestone, which the session still had in its scratch folder. Of the reviewed audit's own
scripts only the comparator `scripts/Compare.lean` was run (unmodified, in place); its other ten scripts were
hash-checked against the committed manifest and not run. The two reviewed executables and the comparator were
executed in place from the author's review directory `…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/`. The pins
are the manifests COMMITTED in this repository
(`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`): lean4export `17da1e16…`,
nanoda_bin `44ec7b3f…` and the pinned `lean` `1b370cfc…`, checked in step 1 and again at the end of step 6; the
comparator `scripts/Compare.lean` `63a85ba0…`, checked in step 1 with the other ten reviewed scripts and again in
step 6 (`manifests/tools.sha256`); the three control fixtures, each checked when step 6 copied it, before its use
(`manifests/exports_and_fixtures.sha256`). No toolchain or dependency was updated."""),
 ('[13]', """   were displayed by no tool call of the session; the session's script audits of the subagent's record found no read
   of a closed module (`../process/orchestrator_transcript_audits.txt`, the line "closed modules" of each phase).""",
  """   were displayed by no tool call of the session; the session's script audits of the subagent's record found no Read
   tool call naming a closed module (`../process/orchestrator_transcript_audits.txt`, the field "closed modules" of
   the Read row of each phase)."""),
]

C = [  # commit_message.txt
 ('[14]', """  modules (new scripts under scripts/plateau_terminal_sliding; one more
  protected evidence directory), run once, by the subagent, into""",
  """  modules (new scripts under scripts/plateau_terminal_sliding;
  docs/m2_plateau_first_single_pass_evidence added to the protected
  archives), run once, by the subagent, into"""),
 ('[15]', """  expected), the identity and inclusion checks, and the session's state
  checks against hash lists taken before the work.""",
  """  expected), the identity and inclusion checks, the subagent's
  inventory, scans and baseline hash check, and the session's state
  checks against hash lists taken before the work."""),
 ('[16]', """session's texts, and ran it; it made the correspondence table and its
other files in the evidence folder with its scripts, and wrote the
report. The orchestrating session (Claude Fable 5.2) fixed the target""",
  """session's texts, and ran it; it wrote the scripts in the evidence
folder and generated with them the correspondence table and its other
files there (the dry-run outputs are Lean's), and wrote the report.
The orchestrating session (Claude Fable 5.2) fixed the target"""),
 ('[17]', """process/; wrote this message; and reviewed the work. The thirteen
verifier outputs, the build outputs and the nanoda logs are tool
output. The attribution line below is the formula that the earlier""",
  """process/; wrote this message; and reviewed the work. The thirteen
verifier outputs are tool output; the build outputs and the nanoda logs
are tool output under, respectively, the subagent's headings and the
session's run records. The attribution line below is the formula that
the earlier"""),
]

os.makedirs(V2)
log = []
for name, reps in (('evidence_README.md', E), ('nanoda_README.md', N), ('commit_message.txt', C)):
    t = open(V1 + '/' + name, encoding='utf-8').read()
    for tag, old, new in reps:
        assert t.count(old) == 1, (name, tag, t.count(old))
        t = t.replace(old, new)
    open(V2 + '/' + name, 'w', encoding='utf-8').write(t)
    a = open(V1 + '/' + name, encoding='utf-8').read().splitlines(keepends=True)
    d = list(difflib.unified_diff(a, t.splitlines(keepends=True), 'v1/' + name, 'v2/' + name, n=0))
    log.append('===== %s: %d replacement(s) answering %s =====\n' % (name, len(reps), ', '.join(r[0] for r in reps)))
    log.extend(d)
    over = [i + 1 for i, l in enumerate(t.split('\n')) if len(l) > (72 if name.endswith('.txt') else 120) and not l.startswith('Attribution:')]
    print('%-22s %d replacements | lines over the width: %s' % (name, len(reps), over))
open(V2 + '/changes_v1_to_v2.txt', 'w', encoding='utf-8').write(''.join(log))
print('written:', sorted(os.listdir(V2)))
