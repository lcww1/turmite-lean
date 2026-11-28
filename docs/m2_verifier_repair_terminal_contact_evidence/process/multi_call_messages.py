#!/usr/bin/env python3
"""Orchestrator: from a transcript COPY, the assistant messages since <ISO start> that carry more than one tool call:
time of the first call, the tools, and for Read/Write/Edit the shortened file paths (no content).
Usage: python3 -I multi_call_messages.py <jsonl> <ISO start>"""
import json, sys
from collections import OrderedDict
path, start = sys.argv[1], sys.argv[2]
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
per = OrderedDict(); seen = set()
for line in open(path, encoding='utf-8', errors='replace'):
    if '"tool_use"' not in line: continue
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts < start or r.get('type') != 'assistant': continue
    msg = r.get('message') or {}
    w = r.get('wireToolInputs') or {}
    for b in msg.get('content') or []:
        if isinstance(b, dict) and b.get('type') == 'tool_use' and b['id'] not in seen:
            seen.add(b['id'])
            inp = w.get(b['id']) if isinstance(w.get(b['id']), dict) else (b.get('input') or {})
            p = (inp.get('file_path') or '').replace(SP, 'SP').replace(REPO, 'REPO')
            per.setdefault(msg.get('id'), []).append((ts[11:19], b.get('name'), p))
multi = [v for v in per.values() if len(v) > 1]
print('assistant messages with tool calls: %d | with more than one: %d | tool calls in them: %d' % (len(per), len(multi), sum(len(v) for v in multi)))
for v in multi:
    print('   %s  %d x %s  -> %s' % (v[0][0], len(v), '/'.join(sorted({x[1] for x in v})), sorted({x[2] for x in v})))
