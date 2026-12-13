#!/usr/bin/env python3
"""Orchestrator (lvs, the north-edge history criterion at the shortest strict gap): the messages by which the session started the subagent and each of its
later phases, extracted from the session's own record (the Agent tool's prompt and the SendMessage texts), each with
the record's time stamp. The addressee field is not copied. Reads the session record; writes <out> (must not exist).
Usage: python3 -I extract_sent.py <session .jsonl> <ISO start> <out>"""
import json, os, sys
path, start, out = sys.argv[1:4]
assert not os.path.exists(out)
seen = set(); rows = []
for line in open(path, encoding='utf-8', errors='replace'):
    if '"tool_use"' not in line: continue
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts < start or r.get('type') != 'assistant': continue
    w = r.get('wireToolInputs') or {}
    for b in (r.get('message') or {}).get('content') or []:
        if isinstance(b, dict) and b.get('type') == 'tool_use' and b.get('name') in ('Agent', 'SendMessage') and b['id'] not in seen:
            seen.add(b['id'])
            inp = w.get(b['id']) if isinstance(w.get(b['id']), dict) else (b.get('input') or {})
            text = inp.get('prompt') if b['name'] == 'Agent' else inp.get('message')
            extra = ('model %s, effort %s, type %s' % (inp.get('model'), inp.get('effort'), inp.get('subagent_type'))) if b['name'] == 'Agent' else 'to the same subagent'
            rows.append((ts, b['name'], extra, text or ''))
with open(out, 'w', encoding='utf-8') as f:
    f.write('Messages from the orchestrating session to its subagent, extracted by script from the session\'s own record\n'
            '(time stamps are the record\'s, UTC). Each brief that a message names is in process/briefs/.\n')
    for ts, name, extra, text in rows:
        f.write('\n===== %s  %s (%s) =====\n%s\n' % (ts, name, extra, text.rstrip('\n')))
print('messages: %d | %s' % (len(rows), ', '.join('%s %s' % (r[0][11:19], r[1]) for r in rows)))
