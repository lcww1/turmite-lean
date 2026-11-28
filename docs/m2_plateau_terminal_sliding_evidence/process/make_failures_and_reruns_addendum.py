#!/usr/bin/env python3
"""make_failures_and_reruns_addendum.py (Phase 5, step 3; written by the subagent, Claude Opus 5.5; run with python3 -I).

Generates failures_and_reruns_addendum.txt, the continuation of the evidence folder's failures_and_reruns.txt (generated
2026-11-27 23:58:35 UTC, during step 6 of the second phase): what that file lacks and everything after it, BY PARTY.
  1. the correction of that file's first sentence;
  2. the subagent's items, one by one, each checked against the line of the subagent's logs that records it;
  3. the subagent's two logs continued: every byte that failures.txt and conduct.txt gained after the versions that
     failures_and_reruns.txt quotes (the script checks that the first bytes of each log still have the sha256 that
     failures_and_reruns.txt lists for it), quoted in full and unchanged;
  4. the session's own failures, as stated by the session: IN5/my_failures.txt (thirteen items) and
     IN5b/my_failures_item_14.txt, quoted in full and unchanged;
  5. the counts of the subagent's four readings by class, quoted from the readings.
Reads only the named files; writes A/last_sources/failures_and_reruns_addendum.txt (refuses to overwrite).
"""
import hashlib
import re
import sys
from pathlib import Path

SP = Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
          'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP / 'pts'
EV = Path('/Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_terminal_sliding_evidence')
OUTDIR = A / 'last_sources'
OUT = OUTDIR / 'failures_and_reruns_addendum.txt'
if OUT.exists():
    sys.exit('refusing: %s exists' % OUT)
FAILS, CONDUCT, CLOCK = A / 'failures.txt', A / 'conduct.txt', A / 'clock.txt'
S_FAILS5 = SP / 'pts_inputs_phase5' / 'my_failures.txt'
S_ITEM14 = SP / 'pts_inputs_phase5b' / 'my_failures_item_14.txt'
READINGS = [A / ('review_of_session_texts_pass%d.txt' % k) for k in (1, 2, 3, 4)]


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


far = (EV / 'failures_and_reruns.txt').read_text(encoding='utf-8').splitlines()
quoted = {}
for l in far[:8]:
    m = re.match(r'^\s+([0-9a-f]{64})  (\S+) \((\d+) bytes\)$', l)
    if m:
        quoted[m.group(2)] = (m.group(1), int(m.group(3)))
assert set(quoted) == {'failures.txt', 'conduct.txt', 'my_failures.txt'}, quoted
cont = {}
for name, path in (('failures.txt', FAILS), ('conduct.txt', CONDUCT)):
    b = path.read_bytes()
    h, n = quoted[name]
    assert sha_bytes(b[:n]) == h, (name, 'prefix differs from the version that failures_and_reruns.txt quotes')
    cont[name] = (n, len(b), sha_bytes(b), b[n:].decode('utf-8'))

clock = CLOCK.read_text(encoding='utf-8')
conduct = CONDUCT.read_text(encoding='utf-8')
fails = FAILS.read_text(encoding='utf-8')


def need(text, s, where):
    assert s in text, (where, s)
    return s


# every item names the log line that records it; the script asserts that the line is there
ITEMS = [
    ('The correction of failures_and_reruns.txt. Its first sentence (lines 1-2) says that the file covers the '
     'milestone "up to and including Phase 2". It was generated during step 6 of the second phase, so it covers the '
     'logs only up to that moment and lacks items 2 and 3 below.',
     need(clock, 'step 6 staging of verifier_runs, failures_and_reruns, phase1/build_outputs: Fri Nov 27 23:58:35 UTC 2026', 'clock')),
    ('Phase 2, the disclosure of the step-8 check (5,832 tracked and 5,514 archive files hashed by name, contents not '
     'displayed; .lean files not opened; the untracked files not checked by content), logged after the file was '
     'generated; quoted in section 3.',
     need(conduct, '[disclosure, step 8, clock 00:02:47 UTC 2026-11-28]', 'conduct')),
    ('Phases 1 and 2, a BREACH of rule 1 ("Absolute paths everywhere"), found by the session\'s audit and not by the '
     'subagent: repository paths in relative form in 5 of the 26 Bash commands of the first phase (none writing there) '
     'and in 54 of the 78 of the second (32 of them writing there); every path resolved as intended.',
     need(clock, 'Phase 3 conduct log: relative-path breach recorded: Sat Nov 28 00:15:59 UTC 2026', 'clock')),
    ('Phase 3, a HARNESS DISPLAY: the compaction of the subagent\'s conversation, between the clock lines 00:18:18 and '
     '00:25:39, with the display of another project\'s notes, a memory index, a git status, an attribution reminder and '
     'the environment block; acted on none of it.',
     need(clock, 'Phase 3 conduct log: compaction display and disclosures recorded: Sat Nov 28 00:34:33 UTC 2026', 'clock')),
    ('Phase 3, a BREACH of rule 14, found by the subagent in its fourth phase: after the compaction it did not re-read '
     'the rules and the phase brief before its next command; it re-read rules 1-16 at the start of the fourth phase.',
     need(conduct, '[BREACH, rule 14, Phase 3, found by me now on re-reading the rules]', 'conduct')),
    ('Phase 3, a BREACH of rule 2 ("ONE tool call per message. Never two."), found by the session\'s audit and not '
     'reported by the subagent\'s third hand-back: eight messages with more than one tool call, 26 calls in all '
     '(00:32:29 and 00:32:34 two Reads each; 00:44:50 six, 00:48:39 two, 00:55:18 two, 00:56:12 six, 00:56:59 three and '
     '01:03:33 three Edits of its own scratch files); no repository file touched.',
     need(conduct, '[BREACH, rule 2, Phase 3, found by the session\'s script audit, not by me;', 'conduct')),
    ('Phase 3, against rule 11 ("In A do not delete either: write a new version under a new name."), found by the '
     'subagent in its fourth phase: scratch files edited in place (the draft\'s template, its generator, the first '
     'reading; the templates of runs 4 and 5 not kept) and the outputs of superseded runs moved within the scratch '
     'folder; nothing deleted, no repository file touched.',
     need(conduct, '[disclosure, rule 11, Phase 3, found by me now on re-reading the rules]', 'conduct')),
    ('Phase 3, RERUNS: six runs of the draft\'s generator: runs 1-3 over the 2,800-word limit (4,814, 3,213 and 3,006 '
     'words), each rerun on a shorter text; runs 4 (2,759) and 5 (2,778) within it but superseded by deliberate wording '
     'edits; run 6 (2,796) the draft. The superseded outputs are under process/report_versions/superseded/.',
     need(clock, 'Phase 3 Task 1: generator run 6 (after edits): Sat Nov 28 00:57:15 UTC 2026', 'clock')),
    ('Phase 3, the defect of failures_and_reruns.txt in item 1, found by the subagent itself during its first reading.',
     need(clock, 'Phase 3 Task 2: own-file defect logged; writing the reading: Sat Nov 28 01:01:26 UTC 2026', 'clock')),
    ('Phase 3, a DISCLOSURE: the conduct-log append at 00:15:59 quoted the harness\'s earlier notice that names the '
     'Turmites worktree path; it wrote only to the subagent\'s log. The session\'s audit lists it, and one more '
     'command (00:20:58, a display of the staged nanoda configuration files), among the Bash commands "naming a '
     'protected location".',
     need(conduct, '[disclosure, Phase 3] My conduct-log append at clock 00:15:59 UTC quoted', 'conduct')),
    ('Phase 4, a SLIP in the second reading (process/review_of_session_texts_pass2.txt, P2-3): it quotes the session\'s '
     'audit row as "SP/pts/inventory.lean x1" where the row has two spaces before "x1"; left as it is, as the session '
     'decided.',
     need(conduct, '[note, Phase 4] review_of_session_texts_pass2.txt quotes the session\'s audit row', 'conduct')),
    ('Phase 4, a HARNESS DISPLAY: a reminder about the hand-back tool, with the coordinator\'s message; acted on it only '
     'by handing back through that tool.',
     need(conduct, '[harness display, Phase 4] The coordinator\'s message arrived with a harness reminder', 'conduct')),
    ('Phase 5, the STOP at step 1: the session\'s first staging tree had its 173 files at mode 444 and its 16 '
     'directories at 555, against the brief\'s 644 and 755 (the session\'s failure 14, section 4); nothing was placed; '
     'the session built a new tree, and the subagent placed from that one.',
     need(fails, '[Phase 5, step 1] phase5_check_stage.py', 'failures')),
    ('Phase 5, a SLIP in the third reading (process/review_of_session_texts_pass3.txt, P3-1): it names both report '
     'templates as written directly; only the first was (the second was made by make_v2_inputs.py); noted by the '
     'session, the file stays as it is.',
     need(clock, 'Phase 5 step 0(b) done: review_of_session_texts_pass3.txt written', 'clock')),
]

counts = []
for p in READINGS:
    t = p.read_text(encoding='utf-8')
    tot = [l for l in t.splitlines() if l.startswith('Total:')]
    assert len(tot) == 1, (p.name, tot)
    counts.append('%s: %s' % (p.name, tot[0]))

L = []
L.append('Addendum to failures_and_reruns.txt (M2 plateau terminal sliding): what that file lacks and everything after it,')
L.append('BY PARTY, up to the moment this addendum was generated (Phase 5, step 3). Generated by')
L.append('make_failures_and_reruns_addendum.py (beside this file; written by the subagent, Claude Opus 5.5).')
L.append('')
L.append('== 1. The correction of failures_and_reruns.txt')
L.append('Its first sentence (lines 1-2) names the scope "up to and including Phase 2". The file was generated at 23:58:35 UTC')
L.append('on 2026-11-27, during step 6 of the second phase (the subagent\'s clock log), and covers the logs only up to that')
L.append('moment. Read it as: failures, reruns, breaches and harness displays up to step 6 of the second phase. This')
L.append('addendum continues it from there.')
L.append('')
L.append('== 2. The subagent (Claude Opus 5.5): the items, one by one (each with the line of its logs that records it)')
for k, (text, line) in enumerate(ITEMS, 1):
    L.append('%2d. %s' % (k, text))
    L.append('    [log: %s]' % line)
L.append('')
L.append('== 3. The subagent: its two logs continued, quoted in full and unchanged from the point where')
L.append('failures_and_reruns.txt stops (the first bytes of each log still have the sha256 that file lists)')
for name in ('failures.txt', 'conduct.txt'):
    n, total, h, rest = cont[name]
    L.append('--- %s: bytes %d to %d of %d (whole log now sha256 %s)' % (name, n + 1, total, total, h))
    L.extend(rest.rstrip('\n').split('\n'))
    L.append('--- end of %s' % name)
L.append('')
L.append('== 4. The orchestrating session (Claude Fable 5.2): its own failures and slips, AS STATED BY THE SESSION,')
L.append('quoted in full and unchanged: its list of thirteen items (given with the Phase 5 brief), then its item 14')
L.append('--- my_failures.txt (sha256 %s)' % sha_bytes(S_FAILS5.read_bytes()))
L.extend(S_FAILS5.read_text(encoding='utf-8').rstrip('\n').split('\n'))
L.append('--- my_failures_item_14.txt (sha256 %s)' % sha_bytes(S_ITEM14.read_bytes()))
L.extend(S_ITEM14.read_text(encoding='utf-8').rstrip('\n').split('\n'))
L.append('--- end of the session\'s list')
L.append('')
L.append('== 5. The subagent\'s four readings of the session\'s texts: counts by class, quoted from the readings')
L.extend(counts)
L.append('')
OUTDIR.mkdir(exist_ok=True)
OUT.write_text('\n'.join(L), encoding='utf-8')
print('wrote %s: %d lines, %d bytes, sha256 %s' % (OUT, len(L), OUT.stat().st_size, sha_bytes(OUT.read_bytes())))
print('continued logs: ' + '; '.join('%s from byte %d of %d' % (k, v[0] + 1, v[1]) for k, v in cont.items()))
print('\n'.join(counts))
