#!/usr/bin/env python3
"""make_main_text_v3.py (Phase 4, second part; written by the subagent, Claude Opus 5.5; run with python3 -I).

Makes the third version of the report, THE FINAL TEXT, from the second by exact replacements labelled with the
findings F1-F3 of the session's Phase 4b brief, and nothing else:
  A/main_text_v2.md                  -> A/main_text_v3.md
and the tag and fact checker for it, from the second version's checker, by exact replacements (paths, five new facts):
  A/scripts/cite_check_main_v2.py    -> A/scripts/cite_check_main_v3.py
Every old text must occur exactly once. Refuses to overwrite. The v2 files are read only and stay unchanged.
Counts the prose words of v3 by the rule of make_main_text_v1.py / _v2.py (whitespace-separated tokens on every line
after the head paragraph that is not a heading line, not a table line and not inside a fenced code block).
Writes the two new files and A/make_main_text_v3_out.txt.
"""
import hashlib
import sys
from pathlib import Path

A = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
         'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/pts')
V2, V3 = A / 'main_text_v2.md', A / 'main_text_v3.md'
C2, C3 = A / 'scripts/cite_check_main_v2.py', A / 'scripts/cite_check_main_v3.py'
LOG = A / 'make_main_text_v3_out.txt'
for p in (V3, C3, LOG):
    if p.exists():
        sys.exit('refusing: %s exists' % p)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


log = ['make_main_text_v3.py: inputs', '  %s  %s' % (sha(V2), V2), '  %s  %s' % (sha(C2), C2)]

TEXT_REPLACEMENTS = [
    ('F3',
     'this text: 0 failures in the subagent\'s check | `process/report_versions/cite_check_main_v1_out.txt`, '
     '`process/report_versions/cite_check_main_v2_out.txt`; the session\'s record |',
     'this text: 0 failures in the subagent\'s check, and the session\'s own check of this text is recorded in '
     '`process/session_citation_check_of_report.txt` | `process/report_versions/cite_check_main_v1_out.txt`, '
     '`process/report_versions/cite_check_main_v3_out.txt`; the session\'s record |'),
    ('F1',
     '`process/failures_and_reruns_addendum.txt` continues the file and corrects that line.',
     '`process/failures_and_reruns_addendum.txt` continues the file and corrects that sentence.'),
    ('F2',
     'and the session\'s audit found them (`process/orchestrator_transcript_audits.txt`), not the subagent\'s third '
     'hand-back.',
     'and the session\'s audit found them (`process/orchestrator_transcript_audits.txt`), not the subagent\'s third '
     'hand-back.\n'
     '- In the third phase it edited its own scratch files in place (the draft\'s template, the draft\'s generator and '
     'its first reading; the templates of runs 4 and 5 were not kept) and moved the outputs of superseded runs within '
     'its scratch folder, against the rule "In `A` do not delete either: write a new version under a new name."; '
     'nothing was deleted and no repository file was touched (logged at 01:12:01 GMT on 2026-11-28, '
     '`process/subagent_conduct.txt`).'),
]
t = V2.read_text(encoding='utf-8')
for label, old, new in TEXT_REPLACEMENTS:
    n = t.count(old)
    assert n == 1, (label, n, old[:80])
    t = t.replace(old, new)
    log.append('text %s replaced 1: %s' % (label, old[:100]))
V3.write_text(t, encoding='utf-8')


def counts(text):
    lines = text.split('\n')
    assert lines[0].startswith('# ')
    i = 1
    while lines[i].strip() == '':
        i += 1
    head_first = i
    while i < len(lines) and lines[i].strip() != '':
        i += 1
    head_end = i
    prose = table_lines = code_lines = heading_lines = 0
    in_code = False
    for n, l in enumerate(lines):
        if n < head_end:
            continue
        if l.startswith('```'):
            in_code = not in_code
            code_lines += 1
            continue
        if in_code:
            code_lines += 1
            continue
        if l.startswith('|'):
            table_lines += 1
            continue
        if l.startswith('#'):
            heading_lines += 1
            continue
        prose += len(l.split())
    assert not in_code
    return dict(head_lines='%d-%d' % (head_first + 1, head_end),
                head_words=sum(len(l.split()) for l in lines[head_first:head_end]), prose_words=prose,
                table_lines=table_lines, code_lines=code_lines, heading_lines=heading_lines, all_tokens=len(text.split()))


wc2, wc3 = counts(V2.read_text(encoding='utf-8')), counts(t)
log.append('wrote %s' % V3)
log.append('  lines %d, bytes %d, sha256 %s' % (t.count('\n'), V3.stat().st_size, sha(V3)))
log.append('word count rule: whitespace-separated tokens on every line after the head paragraph that is not a '
           'heading line (#), not a table line (|) and not inside a fenced code block (```)')
log.append('  v2: ' + ', '.join('%s %s' % kv for kv in wc2.items()))
log.append('  v3: ' + ', '.join('%s %s' % kv for kv in wc3.items()))
log.append('  v3 prose words within 1,800-3,000: %s' % (1800 <= wc3['prose_words'] <= 3000))

NEW_FACTS = r'''FACTS = [
    ('logged at 01:12:01 GMT on 2026-11-28, `process/subagent_conduct.txt`', [
        sub(CLOCK, 'Phase 4: breaches logged (rule 2, rule 14) and rule-11 disclosure: Sat Nov 28 01:12:01'),
        sub(A / 'conduct.txt', '[disclosure, rule 11, Phase 3, found by me now on re-reading the rules]'),
        sub(A / 'conduct.txt', 'Nothing was deleted.')]),
    ('the templates of runs 4 and 5 were not kept', [sub(A / 'conduct.txt', 'run-4 and run-5 templates')]),
    ('"In `A` do not delete either: write a new version under a new name."', [
        sub(SP / 'pts_inputs_open' / 'brief_pts.md', 'In `A` do not delete either: write a new version under a new name.')]),
    ('`process/report_versions/cite_check_main_v3_out.txt`', [
        ('fn', lambda: OUT.name == 'cite_check_main_v3_out.txt', 'this check writes cite_check_main_v3_out.txt')]),
    ('`process/session_citation_check_of_report.txt`', [
        sub(SP / 'pts_inputs_phase4b' / 'brief_pts_phase4b.md', '`process/session_citation_check_of_report.txt`')]),
'''
CHECKER_REPLACEMENTS = [
    ('name', 'cite_check_main_v2.py (Phase 4, Task 1;',
     'cite_check_main_v3.py (Phase 4, second part; made from cite_check_main_v2.py by make_main_text_v3.py;'),
    ('doc', 'Tag and fact check of the final text A/main_text_v2.md.', 'Tag and fact check of the final text A/main_text_v3.md.'),
    ('doc', 'A/cite_check_main_v2_out.txt. Exit 0', 'A/cite_check_main_v3_out.txt. Exit 0'),
    ('path', "TEXT = A / 'main_text_v2.md'", "TEXT = A / 'main_text_v3.md'"),
    ('path', "OUT = A / 'cite_check_main_v2_out.txt'", "OUT = A / 'cite_check_main_v3_out.txt'"),
    ('log', "out = ['cite_check_main_v2.py: %s' % TEXT,", "out = ['cite_check_main_v3.py: %s' % TEXT,"),
    ('facts', 'FACTS = [\n', NEW_FACTS),
]
c = C2.read_text(encoding='utf-8')
for label, old, new in CHECKER_REPLACEMENTS:
    n = c.count(old)
    assert n == 1, (label, n, old)
    c = c.replace(old, new)
    log.append('checker %-5s replaced 1: %s' % (label, old[:90].replace('\n', '\\n')))
C3.write_text(c, encoding='utf-8')
log.append('wrote %s  %s' % (sha(C3), C3))
log.append('v2 files after the run: %s  %s ; %s  %s' % (sha(V2), V2.name, sha(C2), C2.name))
LOG.write_text('\n'.join(log) + '\n', encoding='utf-8')
print('\n'.join(log))
