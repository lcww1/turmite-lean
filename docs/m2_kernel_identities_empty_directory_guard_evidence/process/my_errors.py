#!/usr/bin/env python3
"""Orchestrator: the session's OWN tool results that the harness flagged as errors, since <ISO start>.
Prints for each: the time of the call, the tool, a shortened head of the submitted input and of the error text.
Usage: python3 -I my_errors.py <session .jsonl> <ISO start>     Reads the session's own record only; writes nothing."""
import json, re, sys
path, start = sys.argv[1], sys.argv[2]
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
def short(s, n): return re.sub(r'\s+', ' ', str(s).replace(SP, 'SP').replace(REPO, 'REPO'))[:n]
calls = {}; errs = []
for line in open(path, encoding='utf-8', errors='replace'):
    if '"tool_use"' not in line and '"tool_result"' not in line: continue
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts < start: continue
    c = (r.get('message') or {}).get('content')
    if not isinstance(c, list): continue
    w = r.get('wireToolInputs') or {}
    for b in c:
        if not isinstance(b, dict): continue
        if b.get('type') == 'tool_use' and b.get('id') not in calls:
            calls[b['id']] = (ts, b.get('name'), w.get(b['id']) or b.get('input') or {})
        if b.get('type') == 'tool_result' and b.get('is_error'):
            txt = b.get('content')
            if isinstance(txt, list): txt = ' '.join(x.get('text', '') for x in txt if isinstance(x, dict))
            errs.append((b.get('tool_use_id'), ts, txt))
print('tool calls since %s: %d | error-flagged results: %d' % (start, len(calls), len(errs)))
for i, ts, txt in errs:
    c = calls.get(i)
    if not c: continue
    inp = c[2].get('command') or c[2].get('file_path') or c[2].get('summary') or ''
    print('  call %s  %s | %s' % (c[0][:19], c[1], short(inp, 150)))
    print('      error text: %s' % short(txt, 230))
