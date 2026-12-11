#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): list my own tool calls recorded in my session record since a start stamp.
usage: python3 -I my_calls_since.py <session .jsonl> <ISO start> [<max chars per line>]
Prints, per call: stamp, tool, and for Bash the description, for Read the path with offset/limit, for others the keys.
Then counts by tool, and the Bash commands holding the words lake, lean (as a command word), nanoda, lean4export, verify_."""
import json, re, sys
path, start = sys.argv[1:3]
width = int(sys.argv[3]) if len(sys.argv) > 3 else 170
n = {}
flag = []
for line in open(path, encoding='utf-8'):
    try:
        r = json.loads(line)
    except ValueError:
        continue
    if r.get('type') != 'assistant' or (r.get('timestamp') or '') < start:
        continue
    for b in (r.get('message') or {}).get('content') or []:
        if not isinstance(b, dict) or b.get('type') != 'tool_use':
            continue
        name = b.get('name'); inp = b.get('input') or {}
        n[name] = n.get(name, 0) + 1
        if name == 'Bash':
            d = inp.get('description') or ''
            cmd = inp.get('command') or ''
            s = d
            if re.search(r'(^|[\s;&|(])(lake|lean|nanoda|lean4export)(\s|$)|verify_\w+\.sh', cmd):
                flag.append((r.get('timestamp'), d))
        elif name == 'Read':
            s = '%s %s %s' % (inp.get('file_path'), inp.get('offset') or '', inp.get('limit') or '')
        else:
            s = ','.join(sorted(inp.keys()))
        print(('%s %-6s %s' % (r.get('timestamp'), name[:22], s))[:width])
print('counts:', ' '.join('%s=%d' % kv for kv in sorted(n.items())))
print('Bash commands with a lake/lean/nanoda/lean4export command word or a verify_ script: %d' % len(flag))
for f in flag:
    print('  ', f[0], f[1][:120])
