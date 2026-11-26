"""stage_evidence.py - Phase 3, step 6 of the M2 plateau end-strip milestone: writes two derived evidence files into the
scratch staging folder <scratch>/ev/ (each refused if it exists) and re-checks the transcribed append output.
 1. ev/phase2/build_outputs.txt: the three Phase 2 build logs build_Shadow.txt, build_EndStrip.txt and
    build_Infinitude.txt joined, each under a heading with its size and sha256;
 2. ev/correction/appended_section_as_appended.md: the last 15,796 bytes of docs/m2_plateau_separation_audit_report.md
    (the bytes that were appended), checked to be byte-identical to the pinned fourth version (sha256 5c1d6049...);
 3. the figures of ev/correction/append_once_output_transcribed.txt re-checked against the files as they are now.
Reads files only; starts no process. Run: python3 -I stage_evidence.py <scratch dir>"""
import hashlib
import os
import sys

S = sys.argv[1]
REPO = "/Users/liamwelsh/Claude/turmite-lean"
EVS = os.path.join(S, "ev")


def sha(b):
    return hashlib.sha256(b).hexdigest()


# 1
parts = []
for m in ("Shadow", "EndStrip", "Infinitude"):
    b = open(os.path.join(S, "build_%s.txt" % m), "rb").read()
    parts.append(("==== build_%s.txt (%d bytes, sha256 %s): the final successful output of\n"
                  "     /usr/bin/time -p nice -n 19 lake build TurmiteLean.Highways.PlateauSeparation.%s\n" % (m, len(b), sha(b), m)).encode("utf-8"))
    parts.append(b if b.endswith(b"\n") else b + b"\n")
joined = b"".join(parts)
out1 = os.path.join(EVS, "phase2", "build_outputs.txt")
with open(out1, "xb") as f:
    f.write(joined)
print("written:", out1, len(joined), "bytes, sha256", sha(joined))

# 2
rep = open(REPO + "/docs/m2_plateau_separation_audit_report.md", "rb").read()
tail = rep[34059:]
assert len(rep) == 49855 and len(tail) == 15796, (len(rep), len(tail))
assert sha(tail) == "5c1d604911295b286de1e59bdd1d940deb1b9797055564dcaed2944a478def13", sha(tail)
assert sha(rep[:34059]) == "8c759a394ef3e13fb75bc6c06b81de489d5cb76cf68f4dc006c1edc391f89906"
out2 = os.path.join(EVS, "correction", "appended_section_as_appended.md")
with open(out2, "xb") as f:
    f.write(tail)
print("written:", out2, len(tail), "bytes, sha256", sha(tail), "(equals the pinned fourth version)")

# 3
t = open(os.path.join(EVS, "correction", "append_once_output_transcribed.txt"), encoding="utf-8").read()
for fig in ("audit text 34059 bytes, sha256 8c759a394ef3e13fb75bc6c06b81de489d5cb76cf68f4dc006c1edc391f89906",
            "pinned 15796 bytes, sha256 5c1d604911295b286de1e59bdd1d940deb1b9797055564dcaed2944a478def13",
            "new size: 49855 bytes; line count (LF): 170; sha256 " + sha(rep)):
    assert fig in t, fig
assert rep.count(b"\n") == 170
print("transcribed append output: its figures agree with the files as they are now (sizes, line count, sha256)")
