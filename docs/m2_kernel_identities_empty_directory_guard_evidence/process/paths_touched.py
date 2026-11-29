#!/usr/bin/env python3
"""Orchestrator: from a transcript COPY, the paths of Read/Write/Edit calls since <ISO start> (paths only, shortened),
and the Bash commands that name a protected location (.codex, Claude/Turmites, vant-hunts, .claude, tasks/, .jsonl).
Usage: python3 -I paths_touched.py <jsonl> <ISO start>"""
import json, re, sys
path, start = sys.argv[1], sys.argv[2]
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
def short(s): return re.sub(r'\s+', ' ', (s or '').replace(SP, 'SP').replace(REPO, 'REPO'))
seen = set(); reads = []; writes = []; flagged = []
for line in open(path, encoding='utf-8', errors='replace'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts < start or r.get('type') != 'assistant': continue
    w = r.get('wireToolInputs') or {}
    for b in (r.get('message') or {}).get('content') or []:
        if not (isinstance(b, dict) and b.get('type') == 'tool_use') or b['id'] in seen: continue
        seen.add(b['id'])
        inp = w.get(b['id']) if isinstance(w.get(b['id']), dict) else (b.get('input') or {})
        if b.get('name') == 'Read': reads.append(short(inp.get('file_path', '')))
        elif b.get('name') in ('Write', 'Edit'): writes.append(short(inp.get('file_path', '')))
        elif b.get('name') == 'Bash':
            c = inp.get('command', '')
            body = c.replace(SP, 'SP')
            if re.search(r'\.codex|Claude/Turmites|vant-hunts|/\.claude|/tasks/|\.jsonl', body):
                flagged.append((ts[11:19], short(c)[:220]))
print('Read paths (%d):' % len(reads))
for p in sorted(set(reads)): print('   %s  x%d' % (p, reads.count(p)))
print('Write/Edit paths (%d):' % len(writes))
for p in sorted(set(writes)): print('   %s  x%d' % (p, writes.count(p)))
print('Bash commands naming a protected location: %d' % len(flagged))
for f in flagged: print('   %s %s' % f)
