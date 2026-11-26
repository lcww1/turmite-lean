# Phase 2 step 0: check that the pinned v3 is exactly my v2 with the session's four old/new edits.
# Reads three named files; writes one new output file under A. Starts no process.
import hashlib, difflib
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes"
IN2 = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes_inputs_phase2"
v2 = open(A + "/append_section_v2.md", "rb").read()
v3 = open(IN2 + "/append_section_v3.md", "rb").read()
ed = open(IN2 + "/edits_append_1.txt", "rb").read().decode("utf-8")
out = []
out.append("v2 sha256 %s (%d bytes)" % (hashlib.sha256(v2).hexdigest(), len(v2)))
out.append("v3 sha256 %s (%d bytes, %d LF, starts with LF: %s, ends with LF: %s)" % (
    hashlib.sha256(v3).hexdigest(), len(v3), v3.count(b"\n"), v3.startswith(b"\n"), v3.endswith(b"\n")))
blocks = []
rest = ed
while rest.strip():
    assert rest.startswith("<<<OLD\n"), rest[:40]
    rest = rest[len("<<<OLD\n"):]
    old, rest = rest.split("\n===\n", 1)
    new, rest = rest.split("\n>>>END\n", 1)
    blocks.append((old, new))
out.append("edit blocks parsed: %d" % len(blocks))
t = v2.decode("utf-8")
for n, (old, new) in enumerate(blocks, start=1):
    c = t.count(old)
    out.append("edit %d: old text occurs %d time(s) in v2; old %d chars, new %d chars" % (n, c, len(old), len(new)))
    if c != 1:
        raise SystemExit("\n".join(out) + "\nREFUSED: edit %d does not occur exactly once" % n)
    t = t.replace(old, new)
res = t.encode("utf-8")
out.append("v2 + the four edits == v3 byte for byte: %s" % (res == v3))
# the diff at word level, for the record
for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, v2.decode("utf-8"), v3.decode("utf-8"), autojunk=False).get_opcodes():
    if tag != "equal":
        out.append("  %s v2[%d:%d] -> v3[%d:%d]: %r -> %r" % (tag, i1, i2, j1, j2,
                   v2.decode("utf-8")[i1:i2][:200], v3.decode("utf-8")[j1:j2][:300]))
with open(A + "/step0_diff_out.txt", "x", encoding="utf-8") as g:
    g.write("\n".join(out) + "\n")
print("\n".join(out))
