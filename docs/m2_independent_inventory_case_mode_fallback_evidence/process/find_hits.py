#!/usr/bin/env python3
"""Orchestrator: print, for every submitted Bash command of a transcript COPY since <ISO start>, each match of a
regex with bounded context (submitted tool inputs only; read-only).
usage: python3 -I find_hits.py <copy .jsonl> <ISO start> <regex> [context chars]"""
import json, re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
copy, start, rx = sys.argv[1], sys.argv[2], sys.argv[3]
ctx = int(sys.argv[4]) if len(sys.argv) > 4 else 100
seen, n = set(), 0
for line in open(copy, encoding='utf-8', errors='replace'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts < start or r.get('type') != 'assistant': continue
    w = r.get('wireToolInputs') or {}
    for b in (r.get('message') or {}).get('content') or []:
        if not (isinstance(b, dict) and b.get('type') == 'tool_use' and b.get('name') == 'Bash') or b['id'] in seen: continue
        seen.add(b['id'])
        inp = w.get(b['id']) if isinstance(w.get(b['id']), dict) else (b.get('input') or {})
        c = (inp.get('command', '')).replace(SP, 'SP').replace(REPO, 'REPO')
        for m in re.finditer(rx, c):
            n += 1
            a, z = max(0, m.start() - ctx), min(len(c), m.end() + ctx)
            print('%s ...%s...' % (ts[11:19], re.sub(r'\s+', ' ', c[a:z])))
print('Bash commands: %d | matches: %d' % (len(seen), n))
