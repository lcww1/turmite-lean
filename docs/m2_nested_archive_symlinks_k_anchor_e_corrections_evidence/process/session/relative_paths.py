#!/usr/bin/env python3
"""Orchestrator: from a transcript COPY, count the Bash commands since <ISO start> (and before <ISO end>, if given)
that name a repository path in RELATIVE form (docs/…, scripts/…, TurmiteLean/…) outside a here-document, and those
that write to such a path (install/cp/mv/mkdir/redirect/generator). Prints counts and up to six shortened heads.
Usage: python3 -I relative_paths.py <jsonl> <ISO start> [<ISO end>]"""
import json, re, sys
path, start = sys.argv[1], sys.argv[2]
end = sys.argv[3] if len(sys.argv) > 3 else '9999'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
LEAD = 'cd ' + REPO + ' && '
seen = set(); n = 0; rel = []; wr = []
for line in open(path, encoding='utf-8', errors='replace'):
    if '"tool_use"' not in line: continue
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if not (start <= ts < end) or r.get('type') != 'assistant': continue
    w = r.get('wireToolInputs') or {}
    for b in (r.get('message') or {}).get('content') or []:
        if not (isinstance(b, dict) and b.get('type') == 'tool_use' and b.get('name') == 'Bash') or b['id'] in seen: continue
        seen.add(b['id']); n += 1
        c = (w.get(b['id']) if isinstance(w.get(b['id']), dict) else (b.get('input') or {})).get('command', '')
        body = c[len(LEAD):] if c.startswith(LEAD) else c
        s = re.sub(r"<<-?\s*'?(\w+)'?.*?\n\1\b", ' ', body, flags=re.S).replace(SP, 'SP').replace(REPO, 'REPO')
        if re.search(r'(?:^|[\s"\'=(])(docs|scripts|TurmiteLean)/[A-Za-z_]', s):
            rel.append((ts[11:19], re.sub(r'\s+', ' ', s)[:150]))
            if re.search(r'(install|cp|mv|mkdir)\s[^;&|]*\s(docs|scripts|TurmiteLean)/[^\s;&|]*\s*(?:$|[;&|])', s) or re.search(r'>\s*(docs|scripts|TurmiteLean)/', s) or re.search(r'python3 -I scripts/\S+generate', s) or re.search(r'mkdir\s+(docs|scripts)/', s):
                wr.append((ts[11:19], re.sub(r'\s+', ' ', s)[:150]))
print('Bash commands: %d | naming a repository path in relative form: %d | of them writing to such a path: %d' % (n, len(rel), len(wr)))
for t in rel[:3]: print('   names: %s %s' % t)
for t in wr[:3]: print('   writes: %s %s' % t)
