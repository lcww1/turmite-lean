#!/usr/bin/env python3
"""Orchestrator: from a transcript COPY, list the submitted Bash commands since <ISO start> whose text matches <regex>,
as time, whether the command is a single simple command, and a shortened head (first 200 characters, paths abbreviated).
Usage: python3 -I list_script_runs.py <jsonl> <ISO start> <regex>"""
import json, re, sys
path, start, rx = sys.argv[1], sys.argv[2], re.compile(sys.argv[3])
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
LEAD = 'cd ' + REPO + ' && '
seen = set(); n = 0
for line in open(path, encoding='utf-8', errors='replace'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts < start: continue
    c = (r.get('message') or {}).get('content')
    if not isinstance(c, list): continue
    w = r.get('wireToolInputs') or {}
    for b in c:
        if isinstance(b, dict) and b.get('type') == 'tool_use' and b.get('name') == 'Bash' and b['id'] not in seen:
            seen.add(b['id'])
            cmd = (w.get(b['id']) or b.get('input') or {}).get('command', '')
            if rx.search(cmd):
                body = cmd[len(LEAD):] if cmd.startswith(LEAD) else cmd
                alone = not re.search(r'&&|;|\||\n', body.replace('2>&1', ''))
                n += 1
                print('   %s single-command=%-5s %s' % (ts[11:19], alone, re.sub(r'\s+', ' ', body.replace(SP, 'SP').replace(REPO, 'REPO'))[:200]))
print('   matching commands: %d' % n)
