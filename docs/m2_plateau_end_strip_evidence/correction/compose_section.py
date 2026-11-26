# Compose the section to append: one empty line (a single LF) followed by the body file.
# Usage: compose_section.py BODY OUT. Refuses an existing OUT. Reads one file, writes one file. Starts no process.
import sys, hashlib

body_path, out_path = sys.argv[1], sys.argv[2]
with open(body_path, "rb") as f:
    body = f.read()
problems = []
if not body.endswith(b"\n") or body.endswith(b"\n\n"):
    problems.append("body must end with exactly one LF")
if b"\r" in body:
    problems.append("CR present")
if b"\t" in body:
    problems.append("TAB present")
for n, line in enumerate(body.split(b"\n"), start=1):
    if line.endswith(b" "):
        problems.append("trailing space on body line %d" % n)
if not body.startswith(b"## "):
    problems.append("body must start with a level-2 heading")
try:
    body.decode("utf-8")
except UnicodeDecodeError as e:
    problems.append("not UTF-8: %s" % e)
if problems:
    raise SystemExit("REFUSED: " + "; ".join(problems))
data = b"\n" + body
with open(out_path, "xb") as g:
    g.write(data)
print("wrote %s: %d bytes, %d lines, sha256 %s" % (out_path, len(data), data.count(b"\n"),
      hashlib.sha256(data).hexdigest()))
