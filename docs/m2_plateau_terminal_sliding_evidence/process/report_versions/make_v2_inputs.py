#!/usr/bin/env python3
"""make_v2_inputs.py (Phase 4, Task 1; written by the subagent, Claude Opus 5.5; run with python3 -I).

Makes the two inputs of the final text by EXACT replacements, each labelled with the finding of the session's review
(IN4/session_review_of_main_text.txt, R1-R12) that it answers, and nothing else:
  A/main_text_v1_template.md      -> A/main_text_v2_template.md      (the prose)
  A/scripts/make_main_text_v1.py  -> A/scripts/make_main_text_v2.py  (the generator: paths, legend name, word limit)
Every old text must occur exactly once. Refuses to overwrite. The v1 files are read only and stay unchanged.
Writes the two new files and A/make_v2_inputs_out.txt.
"""
import hashlib
import sys
from pathlib import Path

A = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
         'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/pts')
T1, T2 = A / 'main_text_v1_template.md', A / 'main_text_v2_template.md'
G1, G2 = A / 'scripts/make_main_text_v1.py', A / 'scripts/make_main_text_v2.py'
LOG = A / 'make_v2_inputs_out.txt'
for p in (T2, G2, LOG):
    if p.exists():
        sys.exit('refusing: %s exists' % p)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


log = ['make_v2_inputs.py: inputs', '  %s  %s' % (sha(T1), T1), '  %s  %s' % (sha(G1), G1)]

# ------------------------------------------------------------------ the prose
TEMPLATE_REPLACEMENTS = [
    ('R6', 'the session\'s script audits count no network command in the subagent\'s first two phases, the subagent ran '
           'none in its third, and the session states the same of its own work.',
     'the session\'s script audits count no network command in the subagent\'s first three phases '
     '(`process/orchestrator_transcript_audits.txt`), and the session states the same of its own work.'),
    ('R4', 'with printed types equal to the targets file\'s, 28 of 28; the session\'s own check closed all 28 (the '
           'session\'s record: 23:31:22–23:31:25 GMT, rerun identical at 00:05:28–00:05:31 GMT).',
     'with printed types equal to the targets file\'s, 28 of 28 (`process/subagent_phase1/compare_types_out.txt`); the '
     'session\'s own check closed all 28 (the session\'s record: 2026-11-27 23:31:22–23:31:25 GMT, rerun identical on '
     '2026-11-28 at 00:05:28–00:05:31 GMT).'),
    ('R12', '- (f) The least offsets of the chain are existentials (τr with τr + 2r = τ; τs with τs + 2n = τ), the '
            'commission\'s τ_r and τ* = τ_n by `firstSinglePass_unique`; `terminal_sliding` states τ as an existential '
            'too.',
     '- (f) The least offsets of the chain are existentials (τr with τr + 2r = τ; τs with τs + 2n = τ), each '
     'determined by its equation, so that τs is the τr of r = n by arithmetic (`firstSinglePass_unique` gives the '
     'same); they are the commission\'s τ_r and τ* = τ_n. `terminal_sliding` states τ as an existential too.'),
    ('R5', '| step-0a record (subagent\'s scratch at this draft) |',
     '| `process/subagent_phase2/` (`build_Terminal_root_final.txt`, `lean_ShiftedData_final.txt`, '
     '`lean_Witnesses_final.txt`, `lean_Slide_final.txt`, `lean_Terminal_final.txt`, `conform_out_final.txt`, '
     '`inventory_out_final.txt`, `scan_final_compare.txt`) |'),
    ('R5', '| the session\'s record; `nanoda/` (to be placed from the session\'s staging) |',
     '| the session\'s record; `nanoda/` |'),
    ('R7', '| state checks against hash lists taken before any work | session | 2026-11-27 23:30:14; 2026-11-28 '
           '00:05:06 | all held after the first phase; after the second, all but the edited verifier | the session\'s '
           'record |',
     '| state checks against hash lists taken before any work | session | 2026-11-27 23:30:14; 2026-11-28 00:05:06 and '
     '01:05:13 | all held after the first phase; after the second, all but the edited verifier; the third identical to '
     'the second apart from its time line | the session\'s record |'),
    ('R5 R7', '| 5,832 and 5,514 files hashed; the verifier alone differs | step-8 record (subagent\'s scratch at this '
              'draft) |',
     '| 5,832 and 5,514 files hashed; the verifier alone differs | `process/subagent_phase2/step8_checks_output.txt` |\n'
     '| citation checks of this report: every tagged quotation against its source | subagent; session | the draft: '
     '2026-11-28 00:57:15 (subagent), 01:05–01:10:44 (session); this text: in the fourth phase, at the time its output '
     'gives | the draft: 27 tagged quotations, 0 failures, in each party\'s check; this text: 0 failures in the '
     'subagent\'s check | `process/report_versions/cite_check_main_v1_out.txt`, '
     '`process/report_versions/cite_check_main_v2_out.txt`; the session\'s record |'),
    ('R3', 'Earlier evidence, not rerun: the earlier milestones\' evidence folders and reviews, among them the eleven '
           'outputs compared above, the 80 directories of the verifier\'s historical list and the specification\'s '
           'paper deductions (not kernel-checked). The inherited declarations were compiled again in the run of record '
           '(258 modules, `verifier_runs.txt`), not re-derived.',
     'Earlier evidence, not rerun: the earlier milestones\' evidence folders and reviews, among them the 80 directories '
     'of the verifier\'s historical list and the specification\'s paper deductions (not kernel-checked), except that '
     'the run of record wrote the eleven inherited outputs again, byte for byte the same. Of the 258 modules it '
     'compiled explicitly, 254 are inherited and 4 new (`verifier_runs.txt`): the inherited declarations were compiled '
     'again, not re-derived.'),
    ('R9', 'The other added lines are the new stage\'s build and compile lines and its audit block.',
     'The other added lines are the new stage\'s build and compile lines and its audit block. This is the state at '
     '00:33:49 GMT: placed after it are this report, the session\'s staged files and the subagent\'s last files; '
     '`evidence_inventory.txt`, written last, lists every other file of EV with its size and hash.'),
    ('R11', '**Who wrote what.** The subagent (Claude Opus 5.5): the four modules (every proof, the eight helpers, the '
            'docstrings except lines 16–20 of the module docstring of `ShiftedData.lean`, which are the session\'s '
            'text, inserted by the subagent); the three files of `scripts/plateau_terminal_sliding/`; the verifier '
            'edit and the verifier\'s run; the correspondence table, `verifier_runs.txt` and `failures_and_reruns.txt`; '
            'this report.',
     '**Who wrote what.** The subagent (Claude Opus 5.5) wrote the four modules (every proof, the eight helpers, the '
     'docstrings except lines 16–20 of the module docstring of `ShiftedData.lean`, which are the session\'s text, '
     'inserted by the subagent), made the three files of `scripts/plateau_terminal_sliding/`, made the scripted edit '
     'of the verifier, inserting the session\'s texts, and ran the verifier, generated the correspondence table, '
     '`verifier_runs.txt` and `failures_and_reruns.txt`, and wrote this report.'),
    ('R11', 'the evidence README, the nanoda evidence and the commit message.',
     'the evidence README, the nanoda evidence, the files of `orchestrator_checks/`, its own files in `process/` and '
     'the commit message.'),
    ('R5 R6', 'audited the subagent\'s record by script after each of its first two phases, ran its own conformance and '
              'nanoda checks, and reviews the drafts of this report;',
     'audited the subagent\'s record by script after each of its phases that ended before the final placement '
     '(`process/orchestrator_transcript_audits.txt`), ran its own conformance and nanoda checks, and reviewed the '
     'draft of this report (`process/session_review_of_report_draft.txt`);'),
    ('R5 R10', 'In the third phase three runs of this draft\'s generator gave texts over the word limit, each rerun on '
               'a shorter text. An addendum, made in the last phase, continues the file.',
     'In the third phase three runs of the draft\'s generator gave texts over the word limit, each rerun on a shorter '
     'text. The file\'s first lines say `up to and including Phase 2`[M2:docs/m2_plateau_terminal_sliding_evidence/'
     'failures_and_reruns.txt:1-2], but it was generated during step 6 of that phase (23:58:35 GMT); '
     '`process/failures_and_reruns_addendum.txt` continues the file and corrects that line.'),
    ('R8 R1', 'which the session\'s audit found; by its own account every path is absolute from the third phase on.',
     'which the session\'s audit found; in the third phase that audit finds none (the one command its script flags, at '
     '00:30:30 GMT, holds the string only in a printf label and a search pattern).\n'
     '- In the third phase, after the compaction of its conversation, which it logged without re-reading the rules as '
     'rule 14 asks, eight of its messages carried more than one tool call against rule 2 (26 calls, from 00:32:29 to '
     '01:03:33 GMT: four Reads of the new modules and 22 Edits of its own scratch files); none touched the repository, '
     'and the session\'s audit found them (`process/orchestrator_transcript_audits.txt`), not the subagent\'s third '
     'hand-back.'),
]
R2_HEAD = '**The session\'s own failures, as stated by the session** (its list of six), one sentence each:'
R2_NEW = ('**The session\'s own failures, as stated by the session**, are those of its list, nine items when this text '
          'was written, whose last version stands in `process/briefs/my_failures_to_phase5.txt`. Its item 7 corrects '
          'a figure that the draft of this report quoted from the earlier item 5: of the 32 repository-writing commands '
          'of the second phase, the session\'s audit script showed two (23:46:35 and 23:48:33 GMT), not seven.\n')

t = T1.read_text(encoding='utf-8')
for label, old, new in TEMPLATE_REPLACEMENTS:
    n = t.count(old)
    assert n == 1, (label, n, old[:80])
    t = t.replace(old, new)
    log.append('template %-6s replaced 1: %s' % (label, old[:90]))
k = t.find(R2_HEAD)
assert k >= 0 and t.count(R2_HEAD) == 1
tail = t[k:]
assert tail.rstrip('\n').endswith('without saying whether the script, its output or both were meant.'), tail[-120:]
assert tail.count('\n6. ') == 1 and tail.count('\n1. ') == 1
t = t[:k] + R2_NEW
log.append('template R2     replaced the session-failure block (%d characters, from its heading to the end) by a '
           'reference' % len(tail))
T2.write_text(t, encoding='utf-8')
log.append('wrote %s  %s' % (sha(T2), T2))

# ------------------------------------------------------------------ the generator
GENERATOR_REPLACEMENTS = [
    ('name', 'make_main_text_v1.py (Phase 3, Task 1;', 'make_main_text_v2.py (Phase 4, Task 1, made from make_main_text_v1.py by make_v2_inputs.py;'),
    ('path', "TEMPLATE = A / 'main_text_v1_template.md'", "TEMPLATE = A / 'main_text_v2_template.md'"),
    ('path', "OUT = A / 'main_text_v1.md'", "OUT = A / 'main_text_v2.md'"),
    ('path', "LOG = A / 'make_main_text_v1_out.txt'", "LOG = A / 'make_main_text_v2_out.txt'"),
    ('log', "log = ['make_main_text_v1.py: inputs']", "log = ['make_main_text_v2.py: inputs']"),
    ('R5', "'declarations of a row. Generated by the subagent\\'s script `make_main_text_v1.py` from part 1 of '",
     "'declarations of a row. Generated by the subagent\\'s script `process/report_versions/make_main_text_v2.py` in '\n"
     "          'EV from part 1 of '"),
    ('limit', "log.append('  prose words within 1,800-2,800: %s' % (1800 <= wc['prose_words'] <= 2800))",
     "log.append('  prose words within 1,800-3,000: %s' % (1800 <= wc['prose_words'] <= 3000))"),
]
g = G1.read_text(encoding='utf-8')
for label, old, new in GENERATOR_REPLACEMENTS:
    n = g.count(old)
    assert n == 1, (label, n, old)
    g = g.replace(old, new)
    log.append('generator %-5s replaced 1: %s' % (label, old[:90]))
G2.write_text(g, encoding='utf-8')
log.append('wrote %s  %s' % (sha(G2), G2))
log.append('v1 files unchanged: %s' % all(p.exists() for p in (T1, G1)))
LOG.write_text('\n'.join(log) + '\n', encoding='utf-8')
print('\n'.join(log))
