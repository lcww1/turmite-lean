#!/usr/bin/env python3
"""Orchestrator (lvs): does any text that the session gave to the subagent quote the independent review of the
previous commit? The review is the user message of the session's own record stamped as given (one pasted text); the
texts given to the subagent are the files of the input folders SP/lvs_inputs_* and the session's messages to it
(the Agent and SendMessage inputs since the commission). The script takes every run of <n> consecutive words of the
review (default 8; lower-cased, punctuation at word ends dropped) and counts those that occur in each text, leaving
out the runs that also occur in the commission (which itself restates the review's three corrections) or in the
paper audit. It prints counts and, for a text with shared runs, the first three runs. It never prints the review.
usage: python3 -I review_not_quoted_lvs.py <session .jsonl> <ISO stamp of the review message> <ISO stamp of the commission> [<n>]"""
import glob, json, re, sys
me, rs, cs = sys.argv[1:4]; N = int(sys.argv[4]) if len(sys.argv) > 4 else 8
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/'
def text_of(c):
    if isinstance(c, str): return c
    return '\n'.join(b.get('text', '') for b in c if isinstance(b, dict) and b.get('type') == 'text')
review = None; sent = []
for line in open(me, encoding='utf-8'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp') or ''
    if r.get('type') == 'user' and ts == rs: review = text_of((r.get('message') or {}).get('content'))
    if r.get('type') == 'assistant' and ts >= cs:
        for b in (r.get('message') or {}).get('content') or []:
            if isinstance(b, dict) and b.get('type') == 'tool_use' and b.get('name') in ('Agent', 'SendMessage'):
                i = b.get('input') or {}; sent.append((ts, (i.get('prompt') or '') + (i.get('message') or '')))
assert review and len(review) > 500, 'review message not found'
norm = lambda t: [w.strip('.,;:()[]"\'“”‘’«»`*') for w in t.lower().split()]
def runs(t):
    w = [x for x in norm(t) if x]; return set(' '.join(w[i:i + N]) for i in range(len(w) - N + 1))
rv = runs(review)
comm = runs(open(SP + 'review_lvs/commission_lvs_source_copy.txt', encoding='utf-8').read())
audit = runs(open(WT + 'docs/m2_p3_north_edge_history_forcing_audit.md', encoding='utf-8').read())
own = rv - comm - audit
print('the review: %d characters, %d words, %d distinct runs of %d words | of them also in the commission %d, also in the paper audit %d | left to search for: %d' % (
    len(review), len(norm(review)), len(rv), N, len(rv & comm), len(rv & audit), len(own)))
files = sorted(f for f in glob.glob(SP + 'lvs_inputs_*/*') if not f.endswith('commission_lvs.txt'))
tot = 0
for f in files:
    try: t = open(f, encoding='utf-8').read()
    except Exception: continue
    sh = runs(t) & own; tot += len(sh)
    print('   %-62s shared runs: %d %s' % (f.replace(SP, ''), len(sh), sorted(sh)[:3] if sh else ''))
for ts, t in sent:
    sh = runs(t) & own; tot += len(sh)
    print('   message of %s (%d characters)                    shared runs: %d %s' % (ts, len(t), len(sh), sorted(sh)[:3] if sh else ''))
print('texts searched: %d files and %d messages | shared runs in all: %d' % (len(files), len(sent), tot))
