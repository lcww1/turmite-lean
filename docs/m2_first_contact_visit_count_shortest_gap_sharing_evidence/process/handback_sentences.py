#!/usr/bin/env python3
"""Orchestrator: the subagent's hand-back texts as they stand in the session's own record (read-only; the field
origin.handbackReportText): for each, its stamp, length and first line, and every sentence that contains one of
the given words. usage: python3 -I handback_sentences.py <session .jsonl> <ISO start> <word> [<word> ...]"""
import json, re, sys
path, start, words = sys.argv[1], sys.argv[2], sys.argv[3:]
n = 0
for line in open(path, encoding='utf-8'):
    try: r = json.loads(line)
    except Exception: continue
    ts = r.get('timestamp') or ''
    o = r.get('origin')
    if ts < start or not isinstance(o, dict) or not isinstance(o.get('handbackReportText'), str):
        continue
    t = o['handbackReportText']
    n += 1
    print('=== %d. %s chars=%d | %s' % (n, ts, len(t), t.split('\n')[0][:150]))
    for sent in re.split(r'(?<=[.;])\s+|\n+', t):
        if any(w.lower() in sent.lower() for w in words):
            print('   - ' + sent.strip()[:520])
print('hand-backs since %s: %d' % (start, n))
