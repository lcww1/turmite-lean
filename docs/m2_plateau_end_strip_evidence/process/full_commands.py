#!/usr/bin/env python3
"""Orchestrator: from a transcript COPY, print the full SUBMITTED text (up to 1,500 characters) of the Bash commands
whose time stamp begins with one of the given HH:MM:SS prefixes. Usage: python3 -I full_commands.py <jsonl> <ISO day> <hh:mm:ss> ..."""
import json, sys
path, day, want = sys.argv[1], sys.argv[2], sys.argv[3:]
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
seen = set()
for line in open(path, encoding='utf-8', errors='replace'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if not ts.startswith(day) or r.get('type') != 'assistant': continue
    w = r.get('wireToolInputs') or {}
    for b in (r.get('message') or {}).get('content') or []:
        if isinstance(b, dict) and b.get('type') == 'tool_use' and b.get('name') == 'Bash' and b['id'] not in seen:
            seen.add(b['id'])
            inp = w.get(b['id']) if isinstance(w.get(b['id']), dict) else (b.get('input') or {})
            if any(ts[11:19].startswith(x) for x in want):
                print('--- %s\n%s' % (ts[11:19], inp.get('command', '').replace(SP, 'SP').replace(REPO, 'REPO')[:1500]))
