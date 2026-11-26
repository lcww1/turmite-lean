# Phase 2 step 1: the ONE append of the pinned section to the audit text. Run once, alone in its command.
# (i) the audit text must have sha256 8c759a39...f89906 and 34,059 bytes; (ii) the pinned file must have sha256
# 5c1d6049...def13 and 15,796 bytes - then exactly those bytes are appended; (iii) the result must have 49,855 bytes and
# its first 34,059 bytes must keep the old sha256. Prints the new size, line count and sha256. Starts no process.
import hashlib, os, sys

TARGET = "/Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_separation_audit_report.md"
PINNED = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes_inputs_phase2b/append_section_v4.md"
OLD_SHA, OLD_LEN = "8c759a394ef3e13fb75bc6c06b81de489d5cb76cf68f4dc006c1edc391f89906", 34059
PIN_SHA, PIN_LEN = "5c1d604911295b286de1e59bdd1d940deb1b9797055564dcaed2944a478def13", 15796
NEW_LEN = 49855

def sha(b):
    return hashlib.sha256(b).hexdigest()

before = open(TARGET, "rb").read()
if len(before) != OLD_LEN or sha(before) != OLD_SHA:
    sys.exit("REFUSED before writing: audit text is %d bytes, sha256 %s" % (len(before), sha(before)))
pinned = open(PINNED, "rb").read()
if len(pinned) != PIN_LEN or sha(pinned) != PIN_SHA:
    sys.exit("REFUSED before writing: pinned file is %d bytes, sha256 %s" % (len(pinned), sha(pinned)))
if OLD_LEN + PIN_LEN != NEW_LEN:
    sys.exit("REFUSED before writing: figures inconsistent")
print("checks before the append: audit text %d bytes, sha256 %s; pinned %d bytes, sha256 %s" % (
    len(before), sha(before), len(pinned), sha(pinned)))
with open(TARGET, "ab") as f:
    n = f.write(pinned)
    f.flush()
    os.fsync(f.fileno())
after = open(TARGET, "rb").read()
print("bytes written: %d" % n)
print("new size: %d bytes; line count (LF): %d; sha256 %s" % (len(after), after.count(b"\n"), sha(after)))
print("result has %d bytes as required: %s" % (NEW_LEN, len(after) == NEW_LEN))
print("first %d bytes keep sha256 %s: %s" % (OLD_LEN, OLD_SHA, sha(after[:OLD_LEN]) == OLD_SHA))
print("last %d bytes are the pinned file: %s" % (PIN_LEN, after[OLD_LEN:] == pinned))
if len(after) != NEW_LEN or sha(after[:OLD_LEN]) != OLD_SHA or after[OLD_LEN:] != pinned:
    sys.exit("POST-CHECK FAILED")
print("APPEND DONE")
