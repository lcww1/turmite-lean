"""make_inventory.py -- Phase B step B1.5: write A/evidence_inventory.txt for the evidence directory.
One line per file of docs/m2_growth_clock_integration_evidence other than evidence_inventory.txt itself:
"<SHA-256>  <bytes>  <path relative to the evidence directory>", sorted by path (byte order). No header line.
Refuses symbolic links. Reads the repository; writes only into the scratch directory. The file is then placed by one
cp, alone, as the last write into the evidence directory.
Usage: python3 -I make_inventory.py"""
import hashlib, os, stat

REPO = "/Users/liamwelsh/Claude/turmite-lean"
EV = REPO + "/docs/m2_growth_clock_integration_evidence"
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/gci"
NAME = "evidence_inventory.txt"

rows = []
for root, dirs, names in os.walk(EV):
    for d in dirs:
        assert not os.path.islink(os.path.join(root, d)), "link: " + os.path.join(root, d)
    for n in names:
        p = os.path.join(root, n)
        rel = os.path.relpath(p, EV)
        if rel == NAME:
            continue
        st = os.lstat(p)
        assert stat.S_ISREG(st.st_mode), "not a regular file: " + rel
        h = hashlib.sha256()
        with open(p, "rb") as f:
            for b in iter(lambda: f.read(1 << 20), b""):
                h.update(b)
        rows.append((rel, h.hexdigest(), st.st_size))
rows.sort(key=lambda r: r[0].encode("utf-8"))
text = "".join("%s  %d  %s\n" % (h, size, rel) for rel, h, size in rows)
with open(A + "/" + NAME, "w", encoding="utf-8") as f:
    f.write(text)
print("files listed: %d; total bytes: %d; written: %s" % (len(rows), sum(r[2] for r in rows), A + "/" + NAME))
