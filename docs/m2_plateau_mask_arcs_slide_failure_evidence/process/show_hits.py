#!/usr/bin/env python3
"""Orchestrator: for the Bash commands of a transcript COPY submitted at the given HH:MM:SS times, print each
occurrence of a pattern with bounded context (submitted tool inputs only).
Usage: python3 -I show_hits.py <jsonl> <regex> <context chars> <HH:MM:SS> [...]"""
import json, re, sys
path, rx, ctx, times = sys.argv[1], sys.argv[2], int(sys.argv[3]), set(sys.argv[4:])
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
seen = set()
for line in open(path, encoding='utf-8', errors='replace'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts[11:19] not in times or r.get('type') != 'assistant': continue
    w = r.get('wireToolInputs') or {}
    for b in (r.get('message') or {}).get('content') or []:
        if not (isinstance(b, dict) and b.get('type') == 'tool_use' and b.get('name') == 'Bash') or b['id'] in seen: continue
        seen.add(b['id'])
        inp = w.get(b['id']) if isinstance(w.get(b['id']), dict) else (b.get('input') or {})
        c = (inp.get('command', '')).replace(SP, 'SP').replace(REPO, 'REPO')
        hits = list(re.finditer(rx, c))
        print('%s: command of %d chars, %d hits' % (ts[11:19], len(c), len(hits)))
        for m in hits[:12]:
            a, z = max(0, m.start() - ctx), min(len(c), m.end() + ctx)
            print('   ...%s...' % re.sub(r'\s+', ' ', c[a:z]))
