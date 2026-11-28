#!/usr/bin/env python3
"""Orchestrator: stamps of the session's OWN tool calls since <ISO start> whose tool name or submitted input matches
<regex>: time, tool, a shortened head of the input (120 characters). Reads the session's own record; writes nothing.
Usage: python3 -I my_calls.py <session .jsonl> <ISO start> <regex>"""
import json, re, sys
path, start, rx = sys.argv[1], sys.argv[2], re.compile(sys.argv[3])
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
seen = set()
for line in open(path, encoding='utf-8', errors='replace'):
    if '"tool_use"' not in line: continue
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts < start or r.get('type') != 'assistant': continue
    w = r.get('wireToolInputs') or {}
    for b in (r.get('message') or {}).get('content') or []:
        if isinstance(b, dict) and b.get('type') == 'tool_use' and b['id'] not in seen:
            seen.add(b['id'])
            inp = w.get(b['id']) or b.get('input') or {}
            head = inp.get('command') or inp.get('summary') or inp.get('description') or inp.get('file_path') or inp.get('query') or ''
            if rx.search(b.get('name', '')) or rx.search(head):
                print('%s  %-12s %s' % (ts[:19], b.get('name'), re.sub(r'\s+', ' ', head.replace(SP, 'SP').replace(REPO, 'REPO'))[:120]))
