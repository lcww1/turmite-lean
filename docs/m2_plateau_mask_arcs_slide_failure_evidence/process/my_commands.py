#!/usr/bin/env python3
"""Orchestrator: the session's OWN submitted Bash commands since a given time that match a pattern, with their
stamps and bounded context, read from the session's own record (read-only).
usage: python3 -I my_commands.py <session .jsonl> <ISO start> <regex> [context chars]"""
import json, re, sys
start, rx = sys.argv[2], re.compile(sys.argv[3])
ctx = int(sys.argv[4]) if len(sys.argv) > 4 else 90
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
n = total = 0
for line in open(sys.argv[1], encoding='utf-8'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts < start or r.get('type') != 'assistant': continue
    for c in (r.get('message') or {}).get('content') or []:
        if isinstance(c, dict) and c.get('type') == 'tool_use' and c.get('name') == 'Bash':
            total += 1
            cmd = (c.get('input') or {}).get('command', '').replace(SP, 'SP').replace('/Users/liamwelsh/Claude/turmite-lean', 'REPO')
            hits = [m for m in rx.finditer(cmd)]
            if hits:
                n += 1
                print(ts[:19] + 'Z', '| %d hit(s) |' % len(hits), ' ... '.join(
                    cmd[max(0, m.start() - ctx):m.end() + ctx].replace('\n', ' ') for m in hits[:3]))
print('Bash commands of the session since %s: %d | matching: %d' % (start, total, n))
