#!/usr/bin/env python3
"""Orchestrator (plateau mask arcs and slide failure): extract a message of the author from the session's own record,
by its time stamp, exactly as the record holds it, with one final line feed added. The record must hold the message as
ONE text string (typed or pasted text without the harness's pasted-content tags); anything else stops the script.
Reads the record; writes the one output file (it must not exist).
usage: python3 -I extract_commission.py <session .jsonl> <ISO stamp prefix> <output file>"""
import hashlib, json, os, sys
path, stamp, out = sys.argv[1:4]
assert not os.path.exists(out), 'exists: ' + out
hits = []
for line in open(path, encoding='utf-8'):
    try:
        r = json.loads(line)
    except ValueError:
        continue
    if r.get('type') != 'user' or not str(r.get('timestamp', '')).startswith(stamp):
        continue
    c = r.get('message', {}).get('content')
    if isinstance(c, str):
        hits.append((r['timestamp'], c))
    elif isinstance(c, list):
        texts = [b.get('text') for b in c if isinstance(b, dict) and b.get('type') == 'text']
        if len(c) == 1 and len(texts) == 1:
            hits.append((r['timestamp'], texts[0]))
assert len(hits) == 1, 'records of the author at that stamp holding one text string: %d' % len(hits)
ts, text = hits[0]
assert '<pasted' not in text, 'the text holds a pasted-content tag'
data = (text + '\n').encode('utf-8')
open(out, 'xb').write(data)
print('stamp %s | characters %d | written %d bytes, %d lines, sha256 %s' % (ts, len(text), len(data), data.count(b'\n'), hashlib.sha256(data).hexdigest()))
