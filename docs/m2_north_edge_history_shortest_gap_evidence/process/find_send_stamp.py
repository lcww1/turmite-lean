#!/usr/bin/env python3
"""Orchestrator: the stamps of the session's own Agent and SendMessage tool calls, read from the session's own
record (read-only). usage: python3 -I find_send_stamp.py <session .jsonl> <ISO start>"""
import json, sys
start = sys.argv[2]
for line in open(sys.argv[1], encoding='utf-8'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp', '')
    if ts < start or r.get('type') != 'assistant': continue
    for c in (r.get('message') or {}).get('content') or []:
        if isinstance(c, dict) and c.get('type') == 'tool_use' and c.get('name') in ('Agent', 'SendMessage'):
            i = c.get('input') or {}
            body = i.get('prompt') or i.get('message') or ''
            print(ts, c.get('name'), '| chars %d |' % len(body), repr(body[:110]))
