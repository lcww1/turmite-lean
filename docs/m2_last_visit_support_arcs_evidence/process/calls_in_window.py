#!/usr/bin/env python3
"""Orchestrator: the tool calls of a transcript copy inside a time window, one line each (stamp, tool, shortened
head of the submitted input: a Bash command's first characters, or the path of a Read/Write/Edit). Read-only.
usage: python3 -I calls_in_window.py <jsonl> <ISO start> <ISO end> [<max head characters>]"""
import json, re, sys
path, a, b = sys.argv[1:4]
n = int(sys.argv[4]) if len(sys.argv) > 4 else 110
REPO = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
SP = '/private/tmp/claude-501/s/287161708042/scratchpad'
def short(s): return re.sub(r'\s+', ' ', (s or '').replace(SP, 'SP').replace(REPO, 'REPO'))[:n]
seen = set(); kinds = {}
for line in open(path, encoding='utf-8', errors='replace'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if not (a <= ts <= b): continue
    msg = r.get('message') or {}; c = msg.get('content')
    if not isinstance(c, list): continue
    w = r.get('wireToolInputs') or {}
    for blk in c:
        if isinstance(blk, dict) and blk.get('type') == 'tool_use' and blk['id'] not in seen:
            seen.add(blk['id'])
            inp = w.get(blk['id']) or blk.get('input') or {}
            name = blk.get('name')
            kinds[name] = kinds.get(name, 0) + 1
            head = inp.get('command') if name == 'Bash' else inp.get('file_path') or ''
            extra = ' [background]' if inp.get('run_in_background') else ''
            print(ts[11:23], name, short(head) + extra)
print('calls in the window %s .. %s: %d %s' % (a, b, len(seen), dict(sorted(kinds.items()))))
