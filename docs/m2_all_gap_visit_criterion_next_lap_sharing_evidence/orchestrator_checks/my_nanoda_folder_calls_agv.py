#!/usr/bin/env python3
"""Orchestrator (agv, first-contact visit counts and sharing at v = u + rho + 3; the tool is the previous Lean round's,
with its title and usage line changed — notes below on earlier versions of the tool speak of that round): search of the session's OWN recorded tool calls since
the commission's stamp for any call whose input names a path inside an earlier milestone's nanoda evidence folder
or inside the committed record of the reviewed nanoda audit. Reads the session record; prints, per matching call,
its stamp, the tool, the call's own one-line description (Bash) and the matched repository-relative path tokens
only (no other part of the input). The script classifies nothing: what each listed call did is said in the nanoda
README from the session's reading of this list. Calls that write this very script or a text naming such a path
match too.
usage: python3 -I my_nanoda_folder_calls_agv.py <session .jsonl> <ISO start>"""
import json, re, sys
path, start = sys.argv[1:3]
PAT = re.compile('docs/[A-Za-z0-9_]+' + '_evidence/' + 'nanoda[A-Za-z0-9_./-]*|docs/m6_' + 'nanoda_audit_record[A-Za-z0-9_./-]*')
total = 0
hits = []
for line in open(path, encoding='utf-8'):
    try:
        d = json.loads(line)
    except Exception:
        continue
    ts = d.get('timestamp', '')
    if ts < start:
        continue
    m = d.get('message') or {}
    if m.get('role') != 'assistant':
        continue
    for c in (m.get('content') or []):
        if isinstance(c, dict) and c.get('type') == 'tool_use':
            total += 1
            inp = c.get('input') or {}
            s = json.dumps(inp, ensure_ascii=False)
            found = sorted(set(PAT.findall(s)))
            if found:
                hits.append((ts, c.get('name'), str(inp.get('description', ''))[:90], found))
print("the session's tool calls since %s: %d" % (start, total))
print('calls whose input names a path in an earlier nanoda evidence folder or in the committed record of the reviewed audit: %d' % len(hits))
for ts, name, desc, found in hits:
    print('   %s  %-5s  [%s]  %s' % (ts, name, desc, ' '.join(found)))
