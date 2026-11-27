#!/usr/bin/env python3
"""Orchestrator (plateau first single pass): compose the verbatim record = header template + the commission's bytes.

usage: python3 -I compose_verbatim.py <header template> <commission copy> <out>
The template must contain @@NOW@@ exactly once and end with the rule line '---' and one line break; @@NOW@@ is
replaced by the UTC time at composition. <out> must not exist. The commission's bytes are appended unchanged.
"""
import datetime
import hashlib
import os
import sys

tpl, comm, out = sys.argv[1:4]
assert not os.path.exists(out)
h = open(tpl, "rb").read()
c = open(comm, "rb").read()
assert h.count(b"@@NOW@@") == 1
assert h.endswith(b"\n---\n")
assert c.endswith(b"\n") and b"\r" not in c
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S GMT")
h = h.replace(b"@@NOW@@", now.encode())
with open(out, "wb") as f:
    f.write(h + c)
d = open(out, "rb").read()
n = c.count(b"\n")
assert d.endswith(c)
tail = b"\n".join(d.split(b"\n")[-(n + 1):])
assert tail == c
print("composed at", now)
print("header: %d lines, %d bytes" % (h.count(b"\n"), len(h)))
print("commission: %d lines, %d bytes, sha256 %s" % (n, len(c), hashlib.sha256(c).hexdigest()))
print("record: %d lines, %d bytes, sha256 %s" % (d.count(b"\n"), len(d), hashlib.sha256(d).hexdigest()))
print("its last %d lines are the commission: yes" % n)
print("non-ASCII characters in the header: %s" % sorted({ch for ch in h.decode() if ord(ch) > 127}))
