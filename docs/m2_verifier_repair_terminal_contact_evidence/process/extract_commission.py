#!/usr/bin/env python3
"""Orchestrator (plateau terminal sliding): extract the author's commission from the session's own record.

usage: python3 -I extract_commission.py <session .jsonl> <needle> <out raw> <out text>
Finds the user records (not tool results) whose text contains <needle> inside a pasted-content block; reports each
one's time stamp and block layout; for the LAST such record writes the raw text block to <out raw> and the lines
between the harness's pasted-content tags to <out text> (both must not exist). Prints bounded facts only.
"""
import hashlib
import json
import os
import re
import sys

path, needle, out_raw, out_text = sys.argv[1:5]
assert not os.path.exists(out_raw) and not os.path.exists(out_text)
hits = []
with open(path, encoding="utf-8", errors="strict") as f:
    for ln, line in enumerate(f, 1):
        if needle not in line:
            continue
        try:
            r = json.loads(line)
        except Exception:
            continue
        if r.get("type") != "user":
            continue
        c = (r.get("message") or {}).get("content")
        blocks = []
        if isinstance(c, str):
            blocks = [("text", c)]
        elif isinstance(c, list):
            for b in c:
                if isinstance(b, dict) and b.get("type") == "text":
                    blocks.append(("text", b.get("text", "")))
                elif isinstance(b, dict):
                    blocks.append((b.get("type"), ""))
        with_needle = [k for k, (t, s) in enumerate(blocks)
                       if t == "text" and needle in s and "<pasted_content id=" in s]
        if not with_needle:
            continue
        hits.append((ln, r.get("timestamp"), r.get("isMeta"), r.get("isCompactSummary"), blocks, with_needle))

print("user records containing the needle inside a pasted-content block:", len(hits))
for ln, ts, meta, comp, blocks, wn in hits:
    print("  line %d | stamp %s | isMeta %s | isCompactSummary %s | blocks %s | needle in block(s) %s" % (
        ln, ts, meta, comp, [(t, len(s)) for t, s in blocks], wn))
ln, ts, meta, comp, blocks, wn = hits[-1]
assert len(wn) == 1
raw = blocks[wn[0]][1]
open_tags = re.findall(r"<pasted_content id=\"[0-9a-f]+\">", raw)
close_tags = re.findall(r"</pasted_content id=\"[0-9a-f]+\">", raw)
print("chosen: line %d, stamp %s" % (ln, ts))
print("raw block: %d characters, %d bytes | opening tags %d | closing tags %d" % (
    len(raw), len(raw.encode()), len(open_tags), len(close_tags)))
assert len(open_tags) == 1 and len(close_tags) == 1
a = raw.index(open_tags[0])
b = raw.index(close_tags[0])
before = raw[:a]
after = raw[b + len(close_tags[0]):]
inner = raw[a + len(open_tags[0]):b]
print("text before the opening tag: %d characters; whitespace only: %s" % (len(before), before.strip() == ""))
print("text after the closing tag: %d characters; whitespace only: %s" % (len(after), after.strip() == ""))
assert inner.startswith("\n") and inner.endswith("\n")
text = inner[1:]
lines = text.split("\n")
assert lines[-1] == ""
lines = lines[:-1]
print("lines between the tags: %d | first line %r | last line %r" % (len(lines), lines[0][:90], lines[-1][:90]))
print("lines that are exactly a code fence: %s" % [k + 1 for k, l in enumerate(lines) if l.strip() == "```"])
print("non-ASCII characters: %s" % sorted({ch for ch in text if ord(ch) > 127}))
print("carriage returns: %d | tabs: %d | trailing-space lines: %d" % (
    text.count("\r"), text.count("\t"), sum(1 for l in lines if l != l.rstrip())))
with open(out_raw, "w", encoding="utf-8") as f:
    f.write(raw)
with open(out_text, "w", encoding="utf-8") as f:
    f.write(text)
for p in (out_raw, out_text):
    d = open(p, "rb").read()
    print("%s: %d bytes, %d lines, sha256 %s" % (os.path.basename(p), len(d), d.count(b"\n"), hashlib.sha256(d).hexdigest()))
