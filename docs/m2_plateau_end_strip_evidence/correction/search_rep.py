# Search the unchanged audit text (one named file) for wording related to corrections (a) and (b).
# Reads exactly one file, writes one output file under A. Starts no process.
import sys

SRC = "/Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_separation_audit_report.md"
OUT = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes/search_rep_hits.txt"

PAT_A = ["observ", "no field", "every field", "i + 3", "Π_i", "parity domain", "witness",
         "never", "sequential", "agreement", "agree"]
PAT_B = ["no argument", "argument", "supply", "cannot", "can not", "can't", "impossib", "negation",
         "by construction", "discharg", "handle", "certified", "reachab", "separat", "no reviewed"]

def snippets(line, pat):
    low = line.lower()
    p = pat.lower()
    out = []
    start = 0
    while True:
        k = low.find(p, start)
        if k < 0:
            break
        a = max(0, k - 70)
        b = min(len(line), k + len(p) + 70)
        out.append(line[a:b].replace("\n", " "))
        start = k + len(p)
    return out

with open(SRC, "rb") as f:
    data = f.read()
text = data.decode("utf-8")
lines = text.split("\n")
if lines and lines[-1] == "":
    lines = lines[:-1]

res = []
res.append("source: %s (%d lines, %d bytes)" % (SRC, len(lines), len(data)))
res.append("patterns (a): %r" % PAT_A)
res.append("patterns (b): %r" % PAT_B)
res.append("matching is case-insensitive substring search, line by line")
res.append("")
count_lines = 0
for n, line in enumerate(lines, start=1):
    hits_a = [p for p in PAT_A if p.lower() in line.lower()]
    hits_b = [p for p in PAT_B if p.lower() in line.lower()]
    if not hits_a and not hits_b:
        continue
    count_lines += 1
    res.append("LINE %d  (a): %s  (b): %s" % (n, ", ".join(hits_a) or "-", ", ".join(hits_b) or "-"))
    for p in hits_a + hits_b:
        for s in snippets(line, p):
            res.append("    [%s] ...%s..." % (p, s))
    res.append("")
res.append("lines with at least one hit: %d" % count_lines)

with open(OUT, "x", encoding="utf-8") as g:
    g.write("\n".join(res) + "\n")
print("\n".join(res))
