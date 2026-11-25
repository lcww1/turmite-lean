"""lib_scan.py -- read-only scan of NAMED library modules (no directory walk).

Inputs (all read-only):
  argv[1] = closure list (one module name per line)          OPEN/m2_library_closure_from_edgeclock.txt
  argv[2] = tracked non-Replay names (git ls-files | grep -v Replay) A/lib_names.txt
  argv[3] = remote hash list of the M5 package files            S/inventory/research_lean_before.sha256
  argv[4] = output directory (under A)
Each module path is built from its name and must appear in argv[2] (so no Replay module and no
untracked file is ever opened).  Outputs: lib_hashes.tsv, lib_imports.tsv, lib_decls.tsv.
"""
import hashlib, os, re, sys

REPO = "/Users/liamwelsh/Claude/turmite-lean"
closure = [l.strip() for l in open(sys.argv[1]) if l.strip()]
tracked = set(l.strip() for l in open(sys.argv[2]) if l.strip())
remote = {}
for line in open(sys.argv[3]):
    parts = line.rstrip("\n").split("  ", 1)
    if len(parts) == 2:
        remote[parts[1]] = parts[0]
out = sys.argv[4]

decl_re = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(private|protected|noncomputable|partial|unsafe)\s+)*"
                     r"(?:(private|protected|noncomputable)\s+)*"
                     r"(theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque|axiom)\b\s*([^\s:({\[]*)")
ns_re = re.compile(r"^namespace\s+(\S+)")
end_re = re.compile(r"^end\s*(\S*)")
sec_re = re.compile(r"^section\b\s*(\S*)")

hash_rows, import_rows, decl_rows = [], [], []
for mod in closure:
    rel = mod.replace(".", "/") + ".lean"
    if rel not in tracked or "Replay" in rel:
        print("REFUSED (not a tracked non-Replay file):", rel)
        sys.exit(2)
    path = os.path.join(REPO, rel)
    data = open(path, "rb").read()
    h = hashlib.sha256(data).hexdigest()
    key = "LLRR-area-doubling-20261120/lean/" + rel
    key2 = "LLLLRRRR-growth-law-20261120/lean/" + rel
    r1 = remote.get(key, "ABSENT")
    r2 = remote.get(key2, "ABSENT")
    hash_rows.append((mod, rel, h, len(data), r1, "match" if r1 == h else "DIFF", r2, "match" if r2 == h else "DIFF"))
    text = data.decode("utf-8")
    stack = []
    for i, line in enumerate(text.split("\n"), 1):
        if line.startswith("import "):
            import_rows.append((mod, i, line[len("import "):].strip()))
        m = ns_re.match(line)
        if m:
            stack.append(("ns", m.group(1)))
            continue
        m = sec_re.match(line)
        if m:
            stack.append(("sec", m.group(1)))
            continue
        m = end_re.match(line)
        if m and stack:
            stack.pop()
            continue
        m = decl_re.match(line)
        if m:
            kind = m.group(3)
            name = m.group(4)
            mods = " ".join(x for x in (m.group(1), m.group(2)) if x)
            prefix = ".".join(n for k, n in stack if k == "ns")
            full = (prefix + "." + name) if (prefix and name) else (name or prefix)
            decl_rows.append((mod, i, kind, mods, full, line.strip()[:160]))

with open(os.path.join(out, "lib_hashes.tsv"), "w") as f:
    f.write("module\tpath\tlocal_sha256\tbytes\tremote_sha256_area_doubling\tcmp\tremote_sha256_growth_law\tcmp\n")
    for r in hash_rows:
        f.write("\t".join(map(str, r)) + "\n")
with open(os.path.join(out, "lib_imports.tsv"), "w") as f:
    for r in import_rows:
        f.write("\t".join(map(str, r)) + "\n")
with open(os.path.join(out, "lib_decls.tsv"), "w") as f:
    for r in decl_rows:
        f.write("\t".join(map(str, r)) + "\n")
print("modules", len(hash_rows), "match_area", sum(1 for r in hash_rows if r[5] == "match"),
      "match_growth", sum(1 for r in hash_rows if r[7] == "match"),
      "imports", len(import_rows), "decls", len(decl_rows))
