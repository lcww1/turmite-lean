"""b1_checks.py -- Phase B step B1.6, the file-level checks (read-only; git checks are run separately).
 (iii) the evidence directory: file count, total bytes, forbidden suffixes (.lean .olean .ilean .ndjson), symbolic
       links, executable bits, .DS_Store; every relative path cited in backticks by the report, the completion record,
       the manifest, the correspondence table and the nanoda README resolves to a file or directory (bases tried: the
       evidence directory, its nanoda/ folder, the repository, the committed nanoda-audit evidence).
 (v)   the nine modules, the three scripts/highways files and scripts/verify_parity.sh have the SHA-256 that
       verifier_runs.txt records for run 2, and the five verifier outputs have their run-2 SHA-256.
Usage: python3 -I b1_checks.py [output file]   (default A/b1_checks_out.txt)"""
import hashlib, os, re, stat, sys

REPO = "/Users/liamwelsh/Claude/turmite-lean"
EV = REPO + "/docs/m2_growth_clock_integration_evidence"
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/gci"
OUT = sys.argv[1] if len(sys.argv) > 1 else A + "/b1_checks_out.txt"
out, problems = [], []

def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()

# (iii) scan
files, links, execs, forbidden, dsstore, total = [], [], [], [], [], 0
for root, dirs, names in os.walk(EV):
    for d in dirs:
        if os.path.islink(os.path.join(root, d)):
            links.append(os.path.relpath(os.path.join(root, d), EV))
    for n in names:
        p = os.path.join(root, n)
        rel = os.path.relpath(p, EV)
        st = os.lstat(p)
        if stat.S_ISLNK(st.st_mode):
            links.append(rel); continue
        files.append(rel); total += st.st_size
        if st.st_mode & 0o111:
            execs.append(rel)
        if n.endswith((".lean", ".olean", ".ilean", ".ndjson")):
            forbidden.append(rel)
        if n == ".DS_Store":
            dsstore.append(rel)
out.append("(iii) evidence directory: %d files, %d bytes; links %d, executables %d, forbidden suffixes %d, .DS_Store %d"
           % (len(files), total, len(links), len(execs), len(forbidden), len(dsstore)))
for lab, lst in (("link", links), ("executable", execs), ("forbidden suffix", forbidden), (".DS_Store", dsstore)):
    for x in lst:
        problems.append("%s: %s" % (lab, x))

docs = [REPO + "/docs/m2_growth_clock_integration_report.md", REPO + "/docs/m2_growth_clock_integration_completion_record.md",
        EV + "/INTEGRATION_MANIFEST.md", EV + "/theorem_correspondence.md", EV + "/nanoda/README.md"]
bases = [EV, EV + "/nanoda", REPO, REPO + "/docs/m6_nanoda_audit_record_evidence"]
basenames = {}
for f in files:
    basenames.setdefault(os.path.basename(f), []).append(f)
m5_prefixes = ("LLRR-", "LLLLRRRR-", "clock/", "lean/", "proof/")  # paths on the M5, not in the repository
pathlike = re.compile(r"^[A-Za-z0-9_.\-]+(/[A-Za-z0-9_.\-]*)*$")
cited, unresolved, m5refs, bare = 0, [], [], []
for d in docs:
    if not os.path.isfile(d):
        problems.append("cited document missing: %s" % d); continue
    text = open(d, encoding="utf-8").read()
    seen = set()
    for tok in re.findall(r"`([^`\n]+)`", text):
        t = tok.strip()
        if " " in t or not pathlike.match(t):
            continue
        if "/" not in t and not re.search(r"\.(md|txt|tsv|py|json|sha256|jsonl|csv)$", t):
            continue
        if t in seen:
            continue
        seen.add(t)
        cited += 1
        if t.startswith(m5_prefixes):
            m5refs.append("%s: %s" % (os.path.basename(d), t)); continue
        if any(os.path.exists(os.path.join(b, t.rstrip("/"))) for b in bases):
            continue
        if "/" not in t and t in basenames:
            bare.append("%s: %s -> %s" % (os.path.basename(d), t, ", ".join(basenames[t]))); continue
        unresolved.append("%s: %s" % (os.path.basename(d), t))
out.append("(iii) relative paths cited in backticks by the five documents: %d (distinct within each document); "
           "M5 paths (not expected in the repository): %d; bare file names found inside the evidence directory: %d; "
           "unresolved: %d" % (cited, len(m5refs), len(bare), len(unresolved)))
for b in bare:
    out.append("    bare name: " + b)
for u in unresolved:
    out.append("    unresolved: " + u)
    problems.append("unresolved cited path: " + u)

# (v) hashes against verifier_runs.txt
vr = open(EV + "/verifier_runs.txt", encoding="utf-8").read().split("\n")
inputs = {}
for l in vr:
    m = re.match(r"^\s+((?:TurmiteLean/Highways|scripts/highways)/\S+)\s+([0-9a-f]{64})\s*$", l)
    if m:
        inputs[m.group(1)] = m.group(2)
    m = re.match(r"^\s+scripts/verify_parity\.sh after the second edit \(run 2\)\s+([0-9a-f]{64})\s*$", l)
    if m:
        inputs["scripts/verify_parity.sh"] = m.group(1)
outs = {}
for l in vr:
    m = re.match(r"^\s+(\S+\.txt)\s+run 1 ([0-9a-f]{64})\s+run 2 ([0-9a-f]{64})\s+identical\s*$", l)
    if m:
        outs[m.group(1)] = m.group(3)
ok_in = sum(1 for p, h in inputs.items() if sha(REPO + "/" + p) == h)
ok_out = sum(1 for p, h in outs.items() if sha(EV + "/" + p) == h)
out.append("(v) run-2 inputs recorded: %d, equal now: %d; verifier outputs recorded: %d, equal now: %d"
           % (len(inputs), ok_in, len(outs), ok_out))
for p, h in sorted(inputs.items()):
    if sha(REPO + "/" + p) != h:
        problems.append("input changed: " + p)
for p, h in sorted(outs.items()):
    if sha(EV + "/" + p) != h:
        problems.append("verifier output changed: " + p)
if len(inputs) != 13 or len(outs) != 5:
    problems.append("expected 13 inputs and 5 outputs in verifier_runs.txt, parsed %d and %d" % (len(inputs), len(outs)))

out.append("problems: %d" % len(problems))
for p in problems:
    out.append("    " + p)
text = "\n".join(out) + "\n"
with open(OUT, "w", encoding="utf-8") as f:
    f.write(text)
print(text, end="")
sys.exit(1 if problems else 0)
