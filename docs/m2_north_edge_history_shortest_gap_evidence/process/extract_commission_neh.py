#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): extract the author's pasted
commission from the session's own record, exactly as the record holds it, with one final line feed. The record must
hold exactly one DISTINCT message of the author (stamp and text; a record entry repeated after a context compaction
counts once) whose text contains the marker inside pasted-content tags; its text must be: optional typed words, one
opening pasted-content tag, the pasted lines, one closing pasted-content tag, optional white space. The typed words
before the tag are printed (they are the author's own); the tag's id is never printed or written.
Reads the record; writes the one output file (it must not exist).
usage: python3 -I extract_commission_neh.py <session .jsonl> <marker> <output file>"""
import hashlib, json, os, re, sys
path, marker, out = sys.argv[1:4]
assert not os.path.exists(out), 'exists: ' + out
hits = []
for line in open(path, encoding='utf-8'):
    try:
        r = json.loads(line)
    except ValueError:
        continue
    if r.get('type') != 'user':
        continue
    c = (r.get('message') or {}).get('content')
    texts = []
    if isinstance(c, str):
        texts = [c]
        shape = 'one string'
    elif isinstance(c, list):
        texts = [b.get('text') for b in c if isinstance(b, dict) and b.get('type') == 'text']
        shape = 'list of %d blocks, %d text blocks' % (len(c), len(texts))
    for t in texts:
        if t and marker in t and '<pasted_content' in t:
            hits.append((r.get('timestamp'), shape, t))
distinct = sorted(set(hits))
print('record entries of the author holding the marker and a pasted-content tag: %d | distinct (stamp, shape, text): %d'
      % (len(hits), len(distinct)))
assert len(distinct) == 1
ts, shape, text = distinct[0]
m = re.fullmatch(r'(.*?)<pasted_content id="([^"]*)">\n(.*)\n</pasted_content id="([^"]*)">(\s*)', text, re.S)
assert m, 'unexpected shape'
before, id1, body, id2, after = m.groups()
assert id1 == id2
assert '<pasted_content' not in body and '</pasted_content' not in body and '<pasted_content' not in before
assert marker in body and marker not in before
data = (body + '\n').encode('utf-8')
open(out, 'xb').write(data)
lines = body.split('\n')
print('stamp %s | content shape: %s' % (ts, shape))
print('typed text before the opening tag: %r | after the closing tag: %r' % (before, after))
print('typed characters outside the tags other than white space: %d' % len((before + after).replace(' ', '').replace('\n', '')))
print('pasted lines %d | first line %r | last line begins %r' % (len(lines), lines[0], lines[-1][:60]))
print('empty lines among them: %d | lines that are a code fence: %d' % (sum(1 for l in lines if l == ''), sum(1 for l in lines if l.startswith('```'))))
print('written %d bytes, %d line feeds, sha256 %s' % (len(data), data.count(b'\n'), hashlib.sha256(data).hexdigest()))
print('carriage returns: %d | tabs: %d | non-ASCII characters: %s' % (data.count(b'\r'), data.count(b'\t'), ' '.join(sorted({ch for ch in body if ord(ch) > 127}))))
