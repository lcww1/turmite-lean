#!/usr/bin/env python3
# Orchestrator: extract the text of a subagent hand-back, as the harness delivered it into the session's OWN record,
# and write it to a file (the body only: the harness's frame lines and the sender's id are left out; the two-space
# indent that the harness puts before every line of the report is removed).
# Usage: python3 -I extract_handback_lvs.py <session .jsonl> <ISO start> <first words of the hand-back> <out file (must not exist)> [<ISO end>]
# (the optional end stamp separates two hand-backs that begin with the same words)
# Prints: the record's stamp and type, the number of strings that matched, lines and bytes written, sha256, and
# whether the written text holds an agent-id-shaped token (expect 0).
import sys, json, re, hashlib, os

def strings(o):
    if isinstance(o, str):
        yield o
    elif isinstance(o, dict):
        for v in o.values():
            yield from strings(v)
    elif isinstance(o, list):
        for v in o:
            yield from strings(v)

def main():
    if len(sys.argv) not in (5, 6):
        sys.exit(__doc__ or 'usage: extract_handback_lvs.py <session .jsonl> <ISO start> <first words> <out>')
    path, start, first, out = sys.argv[1:5]
    stop = sys.argv[5] if len(sys.argv) == 6 else '9999'
    if os.path.exists(out):
        sys.exit('refusing to overwrite ' + out)
    frame = 'The report follows:\n'
    hits = []
    with open(path, encoding='utf-8') as f:
        for line in f:
            if first not in line and json.dumps(first)[1:-1] not in line:
                continue
            try:
                d = json.loads(line)
            except Exception:
                continue
            ts = d.get('timestamp') or ''
            if not ts or ts < start or ts > stop:      # a record without a stamp (a request copy) can hold several hand-backs in one string
                continue
            for s in strings(d):
                if '[Subagent hand-back]' in s and frame in s and first in s:
                    hits.append((ts, d.get('type'), s))
    if not hits:
        sys.exit('no hand-back found')
    bodies = []
    for ts, typ, s in hits:
        body = s.split(frame, 1)[1]
        end = body.find('</agent-message>')
        if end >= 0:      # one of the record's forms holds the body without the closing frame line
            body = body[:end]
        lines = body.split('\n')
        while lines and lines[-1].strip() == '':
            lines.pop()
        bad = [l for l in lines if l.strip() and not l.startswith('  ')]
        if bad:
            sys.exit('a non-empty line without the two-space indent: %r' % bad[0][:80])
        text = '\n'.join(l[2:] if l.startswith('  ') else '' for l in lines) + '\n'
        bodies.append((ts, typ, text))
    distinct = sorted(set(b[2] for b in bodies))
    print('matched strings: %d; distinct bodies: %d' % (len(bodies), len(distinct)))
    for ts, typ, _ in bodies:
        print('  record stamp %s type %s' % (ts, typ))
    if len(distinct) != 1:
        sys.exit('more than one distinct body: nothing written')
    text = distinct[0]
    if not text.startswith(first):
        sys.exit('the body does not start with the given first words')
    ids = re.findall(r'\ba[0-9a-f]{16}\b', text)
    with open(out, 'w', encoding='utf-8') as g:
        g.write(text)
    b = text.encode('utf-8')
    print('written: %d lines, %d bytes, sha256 %s' % (text.count('\n'), len(b), hashlib.sha256(b).hexdigest()))
    print('agent-id-shaped tokens in the written text: %d' % len(ids))
    print('longest line: %d characters' % max(len(l) for l in text.split('\n')))

main()
