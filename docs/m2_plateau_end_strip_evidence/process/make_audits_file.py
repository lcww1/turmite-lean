#!/usr/bin/env python3
"""Orchestrator (plateau end strip): collect the script audits of the subagent's transcript copies into one file.
For each phase: audit_phase.py, paths_touched.py and failscan.py (all) on the copy taken after that phase's hand-back,
from the phase's start; lines cut at 300 characters. Reads the copies through those scripts only (submitted tool
inputs, paths, error flags); no transcript text is displayed. usage: python3 -I make_audits_file.py <out file>"""
import subprocess, sys
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
RP = SP + '/review_pes'
PHASES = [
    ('Phase 1 (draft of the appended section; hand-back 1)', 'agent_transcript_P1.jsonl', '2026-11-26T20:51:00'),
    ('Phase 2, step 0 (its check of the pinned third version; stopped with three wording findings)', 'agent_transcript_P2a.jsonl', '2026-11-26T21:27:00'),
    ('Phase 2 resumed (the append, the three modules; hand-back 2)', 'agent_transcript_P2b.jsonl', '2026-11-26T21:35:00'),
    ('Phase 3 (verifier stage, run of record, evidence; hand-back 3)', 'agent_transcript_P3.jsonl', '2026-11-26T22:03:00'),
    ('Phase 4 (its first reading of the session\'s five texts; hand-back 4)', 'agent_transcript_P4.jsonl', '2026-11-26T22:38:00'),
    ('Phase 4b (its second reading)', 'agent_transcript_P4b.jsonl', '@P4B@'),
]
import os
out = []
for label, copy, start in PHASES:
    path = RP + '/' + copy
    if not os.path.exists(path) or start.startswith('@'):
        continue
    out.append('=' * 100)
    out.append('%s — transcript copy %s, tool calls since %s UTC' % (label, copy, start[11:]))
    out.append('=' * 100)
    for name, cmd in (('audit_phase.py', ['python3', '-I', RP + '/audit_phase.py', path, start]),
                      ('paths_touched.py', ['python3', '-I', RP + '/paths_touched.py', path, start]),
                      ('failscan.py all (flagged or failure-marked results of the whole copy)', ['python3', '-I', SP + '/review_pr/failscan.py', path, 'all'])):
        r = subprocess.run(cmd, capture_output=True, text=True)
        out.append('--- ' + name + ' (exit %d)' % r.returncode)
        out.extend(l[:300] for l in (r.stdout + r.stderr).rstrip('\n').split('\n'))
    out.append('')
open(sys.argv[1], 'w', encoding='utf-8').write('\n'.join(out) + '\n')
print('written %s: %d lines' % (sys.argv[1].rsplit('/', 1)[-1], len(out)))
