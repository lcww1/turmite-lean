# Search the 63 named files of the earlier audit's evidence (list built by git ls-files | grep -v Replay,
# saved in evidence_files.txt) for the two corrected sentences and fragments of them.
# Reads only the files named in that list; writes one output file under A. Starts no process.
import os

ROOT = "/Users/liamwelsh/Claude/turmite-lean"
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes"
LIST = os.path.join(A, "evidence_files.txt")
OUT = os.path.join(A, "search_evidence_hits.txt")

PATS = [
    # (a) the sentence of line 69 and fragments
    "For k ≥ i + 3 no field at i observes c, and by the shadow none at j does.",
    "no field at i observes",
    "no field observes",
    "none at j does",
    "observes c",
    "outside every field",
    # (b) the sentence of line 89 and fragments
    "Its conclusion is the negation of record equality, so no argument from the data can supply it.",
    "no argument from the data",
    "can supply it",
    "negation of record equality",
    "no argument",
]

with open(LIST, encoding="utf-8") as f:
    names = [ln.strip() for ln in f if ln.strip()]
for n in names:
    if "Replay" in n or not n.startswith("docs/m2_plateau_separation_audit_evidence/"):
        raise SystemExit("unexpected name in list: %r" % n)

res = ["files searched: %d (from %s)" % (len(names), LIST),
       "patterns (case-sensitive substring, line by line):"]
res += ["  %r" % p for p in PATS]
res.append("")
files_with_hits = []
for name in names:
    path = os.path.join(ROOT, name)
    with open(path, "rb") as f:
        raw = f.read()
    text = raw.decode("utf-8", errors="replace")
    lines = text.split("\n")
    file_hits = []
    for n, line in enumerate(lines, start=1):
        for p in PATS:
            k = line.find(p)
            if k >= 0:
                a = max(0, k - 60)
                b = min(len(line), k + len(p) + 60)
                file_hits.append("  line %d [%s]: ...%s..." % (n, p[:40], line[a:b]))
    if file_hits:
        files_with_hits.append(name)
        res.append("FILE %s (%d bytes)" % (name, len(raw)))
        res += file_hits
        res.append("")
res.append("files with at least one hit: %d" % len(files_with_hits))
res += ["  " + x for x in files_with_hits]

with open(OUT, "x", encoding="utf-8") as g:
    g.write("\n".join(res) + "\n")
print("\n".join(res))
