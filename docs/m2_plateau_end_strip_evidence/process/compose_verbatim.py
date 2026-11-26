#!/usr/bin/env python3
"""Orchestrator: compose the verbatim record = header (template with the clock reading filled in) + the commission.
usage: python3 -I compose_verbatim.py <template> <commission text> <out>   (out must not exist)"""
import datetime
import hashlib
import os
import sys

tpl, comm, out = sys.argv[1:4]
assert not os.path.exists(out)
t = open(tpl, encoding="utf-8").read()
assert t.count("@@NOW@@") == 1 and t.endswith("\n---\n\n")
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S GMT")
t = t.replace("@@NOW@@", now)
c = open(comm, encoding="utf-8").read()
with open(out, "w", encoding="utf-8") as f:
    f.write(t + c)
d = open(out, "rb").read()
print("header clock reading:", now)
print("header lines: %d | commission lines: %d | record lines: %d | bytes %d | sha256 %s" % (
    t.count("\n"), c.count("\n"), d.count(b"\n"), len(d), hashlib.sha256(d).hexdigest()))
