# step8_checks.py — M2 plateau terminal-sliding milestone, Phase 2, step 8 (run with python3 -I from the repository).
# (1) The orchestrator's baseline hash lists B/tracked.sha256 and B/archives_tracked.sha256: every listed non-Lean file
#     is hashed now (named one by one from the list; no directory walk) and compared; listed .lean files are not opened
#     (for them the separate `git diff --name-only` is relied on, as the brief says). Expected: every hash holds except
#     scripts/verify_parity.sh (the one authorised modification).
# (2) The new evidence folder: no file ending in .lean, .olean, .ilean or .ndjson; no symbolic link; no executable bit;
#     the listing with sizes. Reads files only; writes nothing; starts no process.
import hashlib, os, stat, sys

B = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/baseline_pts"
EV = "docs/m2_plateau_terminal_sliding_evidence"
assert os.getcwd() == "/Users/liamwelsh/Claude/turmite-lean", os.getcwd()
ok = True
for listname in ("tracked.sha256", "archives_tracked.sha256"):
    rows = [l.split("  ", 1) for l in open(B + "/" + listname, encoding="utf-8").read().split("\n") if l]
    lean = [p for h, p in rows if p.endswith(".lean")]
    other = [(h, p) for h, p in rows if not p.endswith(".lean")]
    missing, differ = [], []
    for h, p in other:
        if not os.path.isfile(p) or os.path.islink(p):
            missing.append(p)
            continue
        with open(p, "rb") as f:
            if hashlib.sha256(f.read()).hexdigest() != h:
                differ.append(p)
    print("%s: %d entries; %d .lean entries not opened (git diff relied on); %d other files hashed; missing %d %s; "
          "differing %d %s" % (listname, len(rows), len(lean), len(other), len(missing), missing, len(differ), differ))
    ok &= (not missing) and differ in ([], ["scripts/verify_parity.sh"])
print("evidence folder", EV)
bad = []
total = 0
for dp, dn, fn in os.walk(EV, followlinks=False):
    dn.sort()
    for n in sorted(dn + fn):
        p = os.path.join(dp, n)
        st = os.lstat(p)
        kind = "link" if stat.S_ISLNK(st.st_mode) else ("dir" if stat.S_ISDIR(st.st_mode) else "file")
        mode = oct(st.st_mode & 0o777)
        if kind == "link":
            bad.append((p, "symbolic link"))
        if kind == "file":
            total += 1
            if st.st_mode & 0o111:
                bad.append((p, "executable bit"))
            if n.endswith((".lean", ".olean", ".ilean", ".ndjson")):
                bad.append((p, "forbidden suffix"))
        print("  %-5s %s %8d  %s" % (kind, mode, st.st_size if kind == "file" else 0, os.path.relpath(p, EV)))
print("files in the evidence folder: %d; problems (link, executable bit, forbidden suffix): %d %s" % (total, len(bad), bad))
ok &= not bad
print("STEP 8 FILE CHECKS PASSED" if ok else "STEP 8 FILE CHECKS FAILED")
sys.exit(0 if ok else 1)
