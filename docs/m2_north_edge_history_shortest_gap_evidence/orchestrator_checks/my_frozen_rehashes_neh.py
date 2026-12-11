#!/usr/bin/env python3
"""Orchestrator (neh): list, from the session's OWN record, its Bash calls since <ISO start> whose command runs
`shasum` with the digest file frozen_eight.sha256 (the re-hashes of the eight frozen files), each with the stamp of
the call, the stamp of its result where the result record carries one, and the number of result lines that end in
`: OK` and of those that hold `FAILED`. Only the command form `shasum -a 256 -c <path>frozen_eight.sha256` is
listed. Reads the record; writes nothing.
usage: python3 -I my_frozen_rehashes_neh.py <session .jsonl> <ISO start>"""
import json, re, sys
# the command form of a re-hash: the check option directly followed by the digest file (a text that merely
# names the file, such as the command that wrote this tool, is not a re-hash)
# the bodies of here-documents are removed before the test: a tool text that quotes the command form is no run
HEREDOC = re.compile(r"<<'EOF'\n.*?\nEOF(\n|$)", re.S)
RUN = re.compile(r'shasum -a 256 -c \S*frozen_eight\.sha256')
if len(sys.argv) != 3:
    sys.exit(__doc__)
path, start = sys.argv[1:]
calls = {}
rows = []
for line in open(path, encoding='utf-8'):
    try:
        d = json.loads(line)
    except Exception:
        continue
    ts = d.get('timestamp', '')
    c = (d.get('message') or {}).get('content')
    if not isinstance(c, list):
        continue
    for b in c:
        if not isinstance(b, dict):
            continue
        if b.get('type') == 'tool_use' and b.get('name') == 'Bash' and ts >= start:
            cmd = (b.get('input') or {}).get('command', '')
            if RUN.search(HEREDOC.sub('', cmd)):
                calls[b['id']] = ts
        elif b.get('type') == 'tool_result' and b.get('tool_use_id') in calls:
            t = b.get('content')
            if isinstance(t, list):
                t = '\n'.join(x.get('text', '') for x in t if isinstance(x, dict))
            L = (t or '').split('\n')
            rows.append((calls[b['tool_use_id']], ts, sum(1 for l in L if l.rstrip().endswith(': OK')),
                         sum(1 for l in L if 'FAILED' in l)))
seen = set()
print('re-hash calls of the session since %s (call stamp | result stamp | lines ending in ": OK" | lines with FAILED):' % start)
# a result can stand in the record twice, once in a copy without a stamp: the stamped one is taken (sorted last)
for a, r, ok, bad in sorted(rows, key=lambda t: (t[0], t[1] == '', t[1])):
    if a in seen:
        continue
    seen.add(a)
    print('   %s %s | %s | %d | %d' % (a[:10], a[11:19], (r[11:19] if r else 'no stamp'), ok, bad))
missing = sorted(set(calls.values()) - seen)
print('calls listed: %d | calls found without a result record: %d %s' % (len(seen), len(missing), [m[:19] for m in missing]))
