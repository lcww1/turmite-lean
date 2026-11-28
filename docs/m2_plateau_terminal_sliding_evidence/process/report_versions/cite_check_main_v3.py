#!/usr/bin/env python3
"""cite_check_main_v3.py (Phase 4, second part; made from cite_check_main_v2.py by make_main_text_v3.py; written by the subagent, Claude Opus 5.5; run with python3 -I).

Tag and fact check of the final text A/main_text_v3.md.
Part 1, tags (as cite_check_main_v1.py): `text`[M2:path:n] / `text`[M2:path:n-m] / `text`[C:n] must be verbatim from
the cited lines (n-m: lines stripped of indentation, joined by single spaces); every numeric bracket must close a tag.
Part 2, facts: for each listed phrase of the text (the phrase must occur in the text), the numbers, times and counts
it states are looked up in the file that records them (a substring, a regular expression or a small computation).
Reads only the text, the commission copy, the cited repository files and the named record files; writes
A/cite_check_main_v3_out.txt. Exit 0 only if every tag and every fact checks.
"""
import datetime
import re
import sys
from pathlib import Path

SP = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
          'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP / 'pts'
TEXT = A / 'main_text_v3.md'
OUT = A / 'cite_check_main_v3_out.txt'
COMMISSION = SP / 'pts_inputs_open' / 'commission_pts.txt'
REPO = Path('/Users/liamwelsh/Claude/turmite-lean')
EV = REPO / 'docs/m2_plateau_terminal_sliding_evidence'
IN3 = SP / 'pts_inputs_phase3' / 'session_record'
IN4 = SP / 'pts_inputs_phase4'
if OUT.exists():
    sys.exit('refusing: %s exists' % OUT)

text = TEXT.read_text(encoding='utf-8')
out = ['cite_check_main_v3.py: %s' % TEXT,
       'run at %s UTC' % datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S')]

# ------------------------------------------------------------------ part 1: tags
comm = COMMISSION.read_text(encoding='utf-8').splitlines()
assert len(comm) == 71, len(comm)
TAG = re.compile(r'`([^`\n]+)`(\[(?:M2:([^\]:\s]+):(\d+)(?:-(\d+))?|C:(\d+))\])')
BRACKET = re.compile(r'\[(?:M2:[^\]:\s]+:\d+(?:-\d+)?|C:\d+)\]')
tag_spans, cache = set(), {}
tok = tfail = 0
out.append('== part 1: tags')
for m in TAG.finditer(text):
    quoted, bracket, path, n, mm, cn = m.groups()
    tag_spans.add(m.span(2))
    lineno = text.count('\n', 0, m.start()) + 1
    if cn is not None:
        k = int(cn)
        src = comm[k - 1] if 1 <= k <= len(comm) else None
    else:
        assert not path.startswith('/') and '..' not in path.split('/') and 'Replay' not in path, path
        if path not in cache:
            cache[path] = (REPO / path).read_text(encoding='utf-8').splitlines()
        lines = cache[path]
        a, b = int(n), int(mm) if mm else int(n)
        src = (lines[a - 1] if a == b else ' '.join(l.strip() for l in lines[a - 1:b])) if 1 <= a <= b <= len(lines) else None
    good = src is not None and quoted in src
    tok += good
    tfail += not good
    out.append('%s  text line %3d  %-72s  `%s`' % ('OK  ' if good else 'FAIL', lineno, bracket, quoted[:80]))
    if not good:
        out.append('      source: %r' % src)
malformed = [(text.count('\n', 0, m.start()) + 1, m.group(0)) for m in BRACKET.finditer(text) if m.span() not in tag_spans]
for ln, b in malformed:
    out.append('MALFORMED  text line %d  %s' % (ln, b))
out.append('tags: %d | OK: %d | FAIL: %d | malformed brackets: %d' % (tok + tfail, tok, tfail, len(malformed)))

# ------------------------------------------------------------------ part 2: facts
CLOCK = A / 'clock.txt'
STATE = A / 'phase3_state.txt'
IN3CLOCK = IN3 / 'orchestrator_clock_entries_1_to_8.txt'
IN4CLOCK = IN4 / 'session_record' / 'orchestrator_clock_entries_1_to_10.txt'
AUD = IN4 / 'session_record' / 'orchestrator_transcript_audits_to_phase3.txt'
CHK1, CHK2 = IN3 / 'check_after_phase1_output.txt', IN3 / 'check_after_phase2_output.txt'
CHK3 = IN4 / 'session_record' / 'check_after_phase3_output.txt'
FAILS = IN4 / 'my_failures.txt'


def rd(p):
    return p.read_text(encoding='utf-8')


def sub(p, s):
    return ('sub', p, s)


def rx(p, s):
    return ('re', p, s)


def chk_third_state():
    a, b = rd(CHK2).splitlines(), rd(CHK3).splitlines()
    return len(a) == len(b) and [k for k in range(len(a)) if a[k] != b[k]] == [0]


def chk_inventory_theorems():
    rows = [l for l in rd(EV / 'phase1/inventory_out.txt').splitlines() if l.startswith('const | ')]
    return len(rows) == 96 and all(' | theorem | ' in l for l in rows)


def chk_examples():
    return sum(1 for l in rd(EV / 'phase1/conform.lean.txt').splitlines() if l.startswith('example')) == 28


def chk_scan():
    lines = rd(EV / 'phase1/scan.txt').splitlines()
    picked = [l for l in lines if re.match(r'^\s+(whole word sorry|whole word native_decide|substring #eval)\s+:', l)]
    return len(picked) == 12 and all(l.rstrip().endswith(': 0') for l in picked)


def chk_step0a_outputs():
    same = (A / 'conform_out_final.txt').read_bytes() == (EV / 'phase1/conform_out.txt').read_bytes() and \
        (A / 'inventory_out_final.txt').read_bytes() == (EV / 'phase1/inventory_out.txt').read_bytes()
    return same and 'only the ShiftedData line numbers (+1) and its line count (+1) differ: True' in rd(A / 'scan_final_compare.txt')


def chk_multicall():
    sec = rd(AUD).split('--- Phase 3')[-1]
    reads = sum(int(n) for n in re.findall(r'^\s+\d\d:\d\d:\d\d\s+(\d+) x Read', sec, re.M))
    edits = sum(int(n) for n in re.findall(r'^\s+\d\d:\d\d:\d\d\s+(\d+) x Edit', sec, re.M))
    times = re.findall(r'^\s+(\d\d:\d\d:\d\d)\s+\d+ x ', sec, re.M)
    return reads == 4 and edits == 22 and len(times) == 8 and times[0] == '00:32:29' and times[-1] == '01:03:33'


def chk_nine_items():
    t = rd(FAILS)
    return re.search(r'^9\. ', t, re.M) is not None and re.search(r'^10\. ', t, re.M) is None


FACTS = [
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
    ('c2d8f0d7cb95b2e4f13a6a9f6d840421939e3492', [sub(CHK2, 'c2d8f0d7cb95b2e4f13a6a9f6d840421939e3492')]),
    ('parent `6abe849ab7f31281c243b54ba07cc4b7cec383d1`, Lean 4.34.1',
     [sub(IN3CLOCK, 'parent 6abe849ab7f31281c243b54ba07cc4b7cec383d1'), sub(IN3CLOCK, 'leanprover/lean4:v4.34.1')]),
    ('each of their 96 constants depends on at most', [
        sub(EV / 'inclusion_check_output.txt',
            'every terminal-sliding record within {propext, Classical.choice, Quot.sound} (exceptions: 0)')]),
    ('26 also `FirstSinglePass i j τ`; 3 also `i < j`',
     [sub(EV / 'theorem_correspondence.md', 'data equality 28'), sub(EV / 'theorem_correspondence.md', 'least witness 26'),
      sub(EV / 'theorem_correspondence.md', 'order 3')]),
    ('the 96 constants of the four modules are theorems', [('fn', chk_inventory_theorems, 'inventory_out.txt: 96 rows, all theorem')]),
    ('36 named and 60 generated by Lean', [
        sub(EV / 'inclusion_check_output.txt', '96 lines = 96 records (36 public named declarations, 60 generated auxiliary constants')]),
    ('28 of 28 (`process/subagent_phase1/compare_types_out.txt`)', [sub(A / 'compare_types_out.txt', 'identical: 28 of 28')]),
    ('2026-11-27 23:31:22–23:31:25 GMT', [sub(IN3CLOCK, 'my own conformance run 23:31:22-23:31:25 GMT, exit 0, 28 examples closed')]),
    ('2026-11-28 at 00:05:28–00:05:31 GMT', [sub(IN3CLOCK, 'My conformance rerun on the final modules 00:05:28-00:05:31 GMT')]),
    ('22:54:57–22:55:01 GMT on 2026-11-27', [sub(IN3CLOCK, 'Elaborated by the pinned Lean 22:54:57-22:55:01 GMT')]),
    ('| 2026-11-27 23:14:48–23:19:36 |', [sub(CLOCK, 'build ShiftedData attempt 1 start: Fri Nov 27 23:14:48'),
                                         sub(CLOCK, 'build Terminal attempt 1 end: Fri Nov 27 23:19:36')]),
    ('one deprecation warning (`ShiftedData`), one error (`Witnesses`)', [
        sub(A / 'failures.txt', '`if_pos` has been deprecated'), sub(A / 'failures.txt', "Unknown identifier τ")]),
    ('| 2026-11-27 23:20:03–23:20:06 |', [sub(CLOCK, 'lean ShiftedData start: Fri Nov 27 23:20:03'),
                                         sub(CLOCK, 'lean Terminal end: Fri Nov 27 23:20:06')]),
    ('| 2026-11-27 23:21:25–23:25:44 |', [sub(CLOCK, 'conform lean start: Fri Nov 27 23:21:25'),
                                         sub(CLOCK, 'step 5 scan run: Fri Nov 27 23:25:44')]),
    ('28 examples closed, exit 0; 96 constants, all theorems, none private', [
        ('fn', chk_examples, 'conform.lean.txt: 28 examples'), sub(A / 'failures.txt', 'conform.lean 1 run (exit 0)'),
        sub(EV / 'inclusion_check_output.txt', '0 private')]),
    ('no `sorry`, `native_decide` or `#eval`', [('fn', chk_scan, 'scan.txt: the three counts 0 in all four blocks')]),
    ('| 2026-11-27 23:37:32–23:38:25 |', [sub(CLOCK, 'step 0a rebuild start (next command, alone): Fri Nov 27 23:37:32'),
                                         sub(CLOCK, 'step 0a scan final: Fri Nov 27 23:38:25')]),
    ('conformance and inventory outputs identical to the first', [('fn', chk_step0a_outputs, 'final outputs vs phase1/')]),
    ('| 2026-11-27 23:42:31–23:42:39 |', [sub(CLOCK, 'audit dry run start: Fri Nov 27 23:42:31'),
                                         sub(CLOCK, 'statements dry run end: Fri Nov 27 23:42:39')]),
    ('two outputs, later equal byte for byte to those of the run of record', [
        sub(EV / 'inclusion_check_output.txt', 'the terminal-sliding audit file equals the step-1(d) dry-run audit byte for byte'),
        sub(EV / 'inclusion_check_output.txt', 'the terminal-sliding statements file equals the step-1(d) dry-run statements byte for byte')]),
    ('| 2026-11-27 23:46:19 |', [sub(CLOCK, 'step 2 dry run of block (vi): Fri Nov 27 23:46:19')]),
    ('five cases as expected', [sub(EV / 'dryrun_block_vi_output.txt', 'RESULT: all five cases as expected')]),
    ('| 2026-11-27 23:48:15–23:48:19 |', [sub(CLOCK, ': Fri Nov 27 23:48:15'), sub(CLOCK, 'step 3 rehearsal end: Fri Nov 27 23:48:19')]),
    ('93 of 93 cases as expected', [sub(EV / 'refusal_rehearsal_log.txt', 'total: 93 ok, 0 failed (of 93)')]),
    ('| 2026-11-27 23:48:28–23:55:50 |', [sub(CLOCK, '(background, alone): Fri Nov 27 23:48:28'),
                                         sub(CLOCK, '(completion notice: exit code 0): Fri Nov 27 23:55:50')]),
    ('exit 0, `verify_parity: PASS`, no warning or error line, 258 modules compiled explicitly', [
        sub(EV / 'verifier_runs.txt', 'Exit code: 0'),
        sub(EV / 'verifier_runs.txt', "lines containing 'warning' or 'error' (case-insensitive): 0"),
        sub(IN3CLOCK, '258 Compiled lines')]),
    ('254 are inherited and 4 new', [sub(IN3CLOCK, '258 Compiled lines'),
                                     sub(EV / 'verifier_runs.txt', 'Compiled TurmiteLean/Highways/PlateauTerminalSliding/ lines: 4')]),
    ('| 2026-11-27 23:56:25; 2026-11-28 00:05:16 |', [sub(CLOCK, 'Phase 2 step 5 inclusion check: Fri Nov 27 23:56:25'),
                                                     sub(IN3CLOCK, 'My own cmp at 00:05:16 GMT')]),
    ('36 signature blocks; 96 audit records, all within the three foundations, none private', [
        sub(EV / 'inclusion_check_output.txt', '36 signature blocks'), sub(EV / 'inclusion_check_output.txt', '96 lines = 96 records')]),
    ('| 2026-11-28 00:05:39–00:08:28 |', [sub(IN3CLOCK, 'one process at a time, 00:05:39-00:08:28 GMT')]),
    ('`Checked 3554 declarations with no errors`; controls as expected; eight mutated exports rejected', [
        sub(IN3 / 'nanoda_step_outputs' / 'nanoda_s04_out.txt', 'nanoda stdout: Checked 3554 declarations with no errors'),
        sub(IN3CLOCK, 'controls valid 0 / ill-typed 101 / forbidden 1; eight mutated exports each rejected (exit 101)')]),
    ('| 2026-11-27 23:30:14; 2026-11-28 00:05:06 and 01:05:13 |', [
        sub(CHK1, '(2026-11-27 23:30:14 GMT)'), sub(CHK2, '(2026-11-28 00:05:06 GMT)'), sub(CHK3, '(2026-11-28 01:05:13 GMT)')]),
    ('the third identical to the second apart from its time line', [('fn', chk_third_state, 'check_after_phase2 vs _phase3')]),
    ('| 2026-11-28 00:02:47 |', [sub(CLOCK, 'Phase 2 step 8 state check: Sat Nov 28 00:02:47')]),
    ('5,832 and 5,514 files hashed; the verifier alone differs', [
        sub(A / 'step8_checks_output.txt', "5832 other files hashed; missing 0 []; differing 1 ['scripts/verify_parity.sh']"),
        sub(A / 'step8_checks_output.txt', '5514 other files hashed; missing 0 []; differing 0 []')]),
    ('the draft: 2026-11-28 00:57:15 (subagent), 01:05–01:10:44 (session)', [
        sub(CLOCK, 'Phase 3 Task 1: generator run 6 (after edits): Sat Nov 28 00:57:15'),
        sub(IN4 / 'session_review_of_main_text.txt', 'after 01:05 GMT'), sub(IN4CLOCK, '2026-11-28 01:10:44 GMT  10.')]),
    ('the draft: 27 tagged quotations, 0 failures, in each party\'s check', [
        sub(A / 'cite_check_main_v1_out.txt', 'tags: 27 | OK: 27 | FAIL: 0'),
        sub(IN4 / 'session_record' / 'session_citation_check_of_draft.txt', 'tagged quotations: 27 | failures: 0')]),
    ('the 80 directories of the verifier\'s historical list', [
        sub(A / 'phase3_e3_check_out.txt', 'verifier historical list: entries = 80 ; distinct = 80')]),
    ('At 00:33:49 GMT on 2026-11-28', [sub(STATE, 'Sat Nov 28 00:33:49 UTC 2026')]),
    ('(45 lines added, 5 removed)', [sub(STATE, '45\t5\tscripts/verify_parity.sh')]),
    ('the four modules, the three files of `scripts/plateau_terminal_sliding/`, the 39 files of EV and the commission\'s record (47 files)', [
        rx(STATE, r'PlateauTerminalSliding:\s+4\n'), rx(STATE, r'scripts/plateau_terminal_sliding:\s+3\n'),
        rx(STATE, r'm2_plateau_terminal_sliding_evidence:\s+39\n'), sub(STATE, 'm2_plateau_terminal_sliding_instruction_verbatim.md')]),
    ('the author\'s 17 untracked entries are as at the baseline', [sub(CHK2, "author's untracked entries (expect 17): 17")]),
    ('(6,637 tracked files; 5,971 in 103 archive directories; the author\'s 1,514 untracked files)', [
        sub(CHK2, 'all 6637 baseline tracked files'), sub(CHK2, 'archives: 103 directories, 5971 tracked files'),
        sub(CHK2, "the author's 1514 untracked files")]),
    ('of 5,832 tracked and 5,514 archive files that are not Lean sources', [
        sub(A / 'step8_checks_output.txt', '5832 other files hashed'), sub(A / 'step8_checks_output.txt', '5514 other files hashed')]),
    ('lines 16–20 of the module docstring', [sub(A / 'step0a_docstring_diff.txt', '16,19c16,20')]),
    ('three runs of the draft\'s generator gave texts over the word limit', [
        sub(A / 'failures.txt', '4,814 prose words'), sub(A / 'failures.txt', '3,213 prose words, still over 2,800'),
        sub(A / 'failures.txt', '3,006 prose words, still over 2,800')]),
    ('generated during step 6 of that phase (23:58:35 GMT)', [
        sub(CLOCK, 'step 6 staging of verifier_runs, failures_and_reruns, phase1/build_outputs: Fri Nov 27 23:58:35')]),
    ('At 23:25:57 GMT on 2026-11-27', [sub(CLOCK, 'step 6 state check: Fri Nov 27 23:25:57')]),
    ('in 5 of 26 Bash commands of the first phase (none writing) and 54 of 78 of the second (32 writing there)', [
        sub(AUD, 'Bash commands: 26 | naming a repository path in relative form: 5 | of them writing to such a path: 0'),
        sub(AUD, 'Bash commands: 78 | naming a repository path in relative form: 54 | of them writing to such a path: 32')]),
    ('the one command its script flags, at 00:30:30 GMT', [
        sub(AUD, 'Bash commands: 69 | naming a repository path in relative form: 1 | of them writing to such a path: 0'),
        sub(AUD, 'names: 00:30:30')]),
    ('eight of its messages carried more than one tool call', [sub(AUD, 'with more than one: 8 | tool calls in them: 26')]),
    ('(26 calls, from 00:32:29 to 01:03:33 GMT: four Reads of the new modules and 22 Edits of its own scratch files)', [
        ('fn', chk_multicall, 'audit, Phase 3 multi-call list: 8 messages, 4 Reads, 22 Edits, 00:32:29 ... 01:03:33')]),
    ('nine items when this text was written', [('fn', chk_nine_items, 'my_failures.txt: items 1-9')]),
    ('showed two (23:46:35 and 23:48:33 GMT), not seven', [
        sub(FAILS, 'it therefore showed two (23:46:35, the copy of the edited verifier; 23:48:33, the run of record)'),
        sub(FAILS, '"showed 7 of\n   the 32 repository-writing commands of Phase 2"')]),
]

ffail = fok = 0
out.append('== part 2: facts')
for phrase, checks in FACTS:
    present = phrase in text
    results = []
    for c in checks:
        if c[0] == 'fn':
            results.append((c[2], bool(c[1]())))
        elif c[0] == 'sub':
            results.append(('%s contains %r' % (c[1].name, c[2][:60]), c[2] in rd(c[1])))
        else:
            results.append(('%s matches %r' % (c[1].name, c[2]), re.search(c[2], rd(c[1])) is not None))
    good = present and all(r for _, r in results)
    fok += good
    ffail += not good
    out.append('%s  %s%s' % ('OK  ' if good else 'FAIL', phrase[:100], '' if present else '   <- phrase NOT in the text'))
    for desc, r in results:
        if not r:
            out.append('      failed: %s' % desc)
out.append('facts: %d | OK: %d | FAIL: %d' % (fok + ffail, fok, ffail))
out.append('files cited by tags: ' + ', '.join(sorted(cache)))
OUT.write_text('\n'.join(out) + '\n', encoding='utf-8')
print('\n'.join(out))
sys.exit(0 if tfail == 0 and not malformed and ffail == 0 else 1)
