#!/usr/bin/env python3
"""Orchestrator (plateau first single pass): find the author's issuing message in the session's own record.

usage: python3 -I find_issue_message.py <session .jsonl> <needle> <commission path> <out json>
Reports, with bounded output:
  * every user record (not a tool result) whose own text contains <needle>: line, stamp, block layout, and the
    text of the block containing the needle when it is at most 400 characters and holds no pasted-content tag;
  * every assistant tool call whose input names <commission path>, and the stamp of the record carrying its result.
Writes the chosen message (the LAST matching user record) and the stamps to <out json> (must not exist).
"""
import hashlib
import json
import os
import sys

path, needle, cpath, out = sys.argv[1:5]
assert not os.path.exists(out)
users = []
calls = {}
results = {}
with open(path, encoding="utf-8", errors="strict") as f:
    for ln, line in enumerate(f, 1):
        if needle not in line and cpath not in line and "tool_result" not in line:
            continue
        try:
            r = json.loads(line)
        except Exception:
            continue
        t = r.get("type")
        c = (r.get("message") or {}).get("content")
        if t == "user":
            blocks = []
            if isinstance(c, str):
                blocks = [("text", c)]
            elif isinstance(c, list):
                for b in c:
                    if isinstance(b, dict) and b.get("type") == "text":
                        blocks.append(("text", b.get("text", "")))
                    elif isinstance(b, dict):
                        blocks.append((b.get("type"), ""))
                        if b.get("type") == "tool_result" and b.get("tool_use_id") in calls:
                            results[b.get("tool_use_id")] = (ln, r.get("timestamp"))
            wn = [k for k, (bt, s) in enumerate(blocks) if bt == "text" and needle in s]
            if wn:
                users.append((ln, r.get("timestamp"), r.get("isMeta"), r.get("isCompactSummary"), blocks, wn))
        elif t == "assistant" and isinstance(c, list):
            for b in c:
                if isinstance(b, dict) and b.get("type") == "tool_use" and cpath in json.dumps(b.get("input", {})):
                    calls[b.get("id")] = (ln, r.get("timestamp"), b.get("name"))

print("user records whose own text contains the needle:", len(users))
for ln, ts, meta, comp, blocks, wn in users:
    print("  line %d | stamp %s | isMeta %s | isCompactSummary %s | blocks %s | needle in block(s) %s" % (
        ln, ts, meta, comp, [(bt, len(s)) for bt, s in blocks], wn))
ln, ts, meta, comp, blocks, wn = users[-1]
assert len(wn) == 1
text = blocks[wn[0]][1]
assert "pasted_content" not in text
print("chosen: line %d, stamp %s, %d characters, %d bytes, sha256 %s" % (
    ln, ts, len(text), len(text.encode()), hashlib.sha256(text.encode()).hexdigest()))
if len(text) <= 400:
    print("text: %r" % text)
print("tool calls naming the commission path: %d" % len(calls))
rows = []
for k in sorted(calls, key=lambda k: calls[k][0]):
    cl, cts, name = calls[k]
    rl, rts = results.get(k, (None, None))
    rows.append({"tool": name, "call_line": cl, "call_stamp": cts, "result_line": rl, "result_stamp": rts})
    print("  %s | call line %d stamp %s | result line %s stamp %s" % (name, cl, cts, rl, rts))
with open(out, "w", encoding="utf-8") as f:
    json.dump({"message_line": ln, "message_stamp": ts, "message_text": text, "calls": rows}, f, indent=1)
    f.write("\n")
print("wrote", os.path.basename(out))
