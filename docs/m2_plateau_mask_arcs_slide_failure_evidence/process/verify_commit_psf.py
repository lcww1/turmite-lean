#!/usr/bin/env python3
"""Orchestrator (plateau mask arcs and slide failure): read-only verification of the commit against my own files.

usage: python3 -I verify_commit_psf.py <commit> <my message file> <my path list> <my staging manifest>
Reads the commit object, its tree and its blobs with `git cat-file`, `git ls-tree` and `git diff-tree`; writes nothing.
It checks: the one parent; the message (identical to my file; the standing trailer lines); the commit's paths against
my list (all added, all inside the authorised set); the seven new source files against the frozen digests; the
INHERITED PATHS against the parent's tree, entry by entry (mode and blob identity); the verifier and its drivers; my
staged files against the committed blobs; the committed blobs against the files on disk; the inventory against the
other evidence files; modes and forbidden suffixes.
"""
import hashlib, re, subprocess, sys

REPO = "/Users/liamwelsh/Claude/turmite-lean"
EVREL = "docs/m2_plateau_mask_arcs_slide_failure_evidence"
BASE = "efe781adb7b75779cb82aa434c9eac8e3acf7dcb"
REC = "docs/m2_plateau_mask_arcs_slide_failure_instruction_verbatim.md"
REC_SHA = "ebaf22f72c9ca7bad41174264bea1c484820a32ff77fa8292aa64b24caf1bd50"
REP = "docs/m2_plateau_mask_arcs_slide_failure_report.md"
INV = EVREL + "/process/inventory.txt"
OK_NEW = re.compile(r"^(docs/m2_plateau_mask_arcs_slide_failure_instruction_verbatim\.md|docs/m2_plateau_mask_arcs_slide_failure_report\.md"
                    r"|docs/m2_plateau_mask_arcs_slide_failure_evidence/[A-Za-z0-9_./-]+"
                    r"|TurmiteLean/Highways/PlateauSlideFailure/(MaskArcs|SlideFailure)\.lean"
                    r"|scripts/plateau_slide_failure/(KernelAudit\.lean|TheoremStatements\.lean|check_outputs\.py|expected_theorem_statements\.txt|verify_plateau_slide_failure\.sh))$")
FROZEN = {
    "TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean": "b482ba4df0f542cccd16545c3819add5d2b23370ab1b9fcbb7286396ffe1ee06",
    "TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean": "c3048b6e518cddc8ae1b5b59e37981f47f377a86572e61cc008530560c4218c4",
    "scripts/plateau_slide_failure/KernelAudit.lean": "72a2d47b8e74543e97a1ab53c188685255b07013bad348b9f9b274457a764ad2",
    "scripts/plateau_slide_failure/TheoremStatements.lean": "099576124b6daba8faea22aebce476c6ed5269f7e8fa82398b4985f4b3cd9a6f",
    "scripts/plateau_slide_failure/check_outputs.py": "a8452fc32680d698109a8da70d05fdac91a9b0925966d5c3c1ff8abd35dee9b1",
    "scripts/plateau_slide_failure/expected_theorem_statements.txt": "4510d32893ff852b720999e3bcb499572c66cd6a14d7ad5583da6da5b076b18a",
    "scripts/plateau_slide_failure/verify_plateau_slide_failure.sh": "ff12019903c3978b43c563b3f50eafd6a8d60083483ddc4ecebdb6ca74563784",
}
VERIFIER = ["scripts/verify_parity.sh", "scripts/plateau_terminal_sliding/KernelReference.lean", "scripts/plateau_terminal_sliding/KernelAudit.lean",
            "scripts/plateau_terminal_sliding/TheoremStatements.lean", "scripts/plateau_terminal_sliding/generate_plateau_terminal_sliding_statement_checks.py",
            "scripts/verify_preserved_milestones.py"]
TRAILERS = [
    "Attribution: Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable 5.2 session.",
    "",
    "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
    "Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>",
]


def git(*args):
    return subprocess.run(["git", "-C", REPO, *args], check=True, capture_output=True).stdout


def sha(b):
    return hashlib.sha256(b).hexdigest()


def tree(rev):
    out = {}
    for l in git("ls-tree", "-r", "-z", rev).decode().split("\0"):
        if l:
            meta, path = l.split("\t", 1)
            mode, kind, blob = meta.split()
            out[path] = (mode, kind, blob)
    return out


def main():
    commit, msgfile, pathfile, manifest = sys.argv[1:5]
    full = git("rev-parse", commit).decode().strip()
    print("commit:", full)
    raw = git("cat-file", "commit", commit)
    head, _, message = raw.partition(b"\n\n")
    parents = [l.split()[1].decode() for l in head.split(b"\n") if l.startswith(b"parent ")]
    print("parents:", parents, "| the one parent is the accepted commit:", parents == [BASE])
    mine = open(msgfile, "rb").read()
    print("commit message bytes:", len(message), "| my file bytes:", len(mine), "| identical:", message == mine,
          "| identical up to trailing newlines:", message.rstrip(b"\n") == mine.rstrip(b"\n"))
    print("my message file sha256:", sha(mine))
    lines = message.decode().rstrip("\n").split("\n")
    print("message lines:", len(lines), "| its last four lines are the standing formula:", lines[-4:] == TRAILERS)
    print("non-ASCII characters in the message:", sorted(set(c for c in message.decode() if ord(c) > 126)))

    st = {}
    for l in git("diff-tree", "--no-commit-id", "--name-status", "-r", "--no-renames", commit).decode().splitlines():
        letter, path = l.split("\t", 1)
        st[path] = letter
    want = [l.strip() for l in open(pathfile) if l.strip()]
    print("paths in the commit:", len(st), "| paths in my list:", len(want), "| same set:", set(st) == set(want))
    for p in sorted(set(st) - set(want)): print("   in the commit only:", p)
    for p in sorted(set(want) - set(st)): print("   in my list only:", p)
    print("status letters:", {k: sum(1 for v in st.values() if v == k) for k in sorted(set(st.values()))}, "| every path is an addition:", set(st.values()) == {"A"})
    bad = [p for p, v in st.items() if not (v == "A" and OK_NEW.match(p))]
    print("paths outside the authorised set:", len(bad)); [print("   NOT AUTHORISED:", v) for v in bad]
    print("paths under TurmiteLean:", sorted(p for p in st if p.startswith("TurmiteLean")))
    print("paths under scripts:", sorted(p for p in st if p.startswith("scripts/")))
    print("build files among the paths (expect none):", sorted(p for p in st if p.startswith(("lakefile", "lake-manifest", "lean-toolchain"))))
    okf = 0
    for q, h in FROZEN.items():
        good = q in st and sha(git("cat-file", "blob", commit + ":" + q)) == h
        okf += good
        if not good: print("   NOT the frozen version:", q)
    print("the seven new source files: committed blobs equal to the frozen digests: %d of %d" % (okf, len(FROZEN)))

    # the inherited paths against the parent's tree: mode and blob identity, entry by entry
    tb, tc = tree(BASE), tree(commit)
    changed = sorted(p for p in tb if tc.get(p) != tb[p])
    print("tracked paths: accepted commit %d | this commit %d | added %d" % (len(tb), len(tc), len(set(tc) - set(tb))))
    print("inherited paths (every path of the accepted commit's tree): %d | present in this commit with the same mode and the same blob: %d | missing or different: %d %s" % (
        len(tb), len(tb) - len(changed), len(changed), changed[:5]))
    print("paths of this commit that are not in the accepted commit's tree = the commit's own paths:", set(tc) - set(tb) == set(st))
    for q in VERIFIER:
        print("   %s: same blob as in the accepted commit: %s" % (q, tb.get(q) is not None and tb.get(q) == tc.get(q)))
    m6 = [p for p in tb if "/m6_" in p or p.startswith("docs/m6_")]
    print("inherited paths with m6_ in a docs name: %d | of them changed: %d" % (len(m6), len([p for p in m6 if tc.get(p) != tb[p]])))
    prev = [p for p in tb if p.startswith("docs/m2_independent_inventory_case_mode_fallback_evidence/")]
    print("inherited paths under the previous milestone's evidence folder: %d | of them changed: %d" % (len(prev), len([p for p in prev if tc.get(p) != tb[p]])))
    lean = [p for p in tb if p.endswith(".lean") or p in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")]
    print("inherited Lean sources and build files: %d | of them changed: %d" % (len(lean), len([p for p in lean if tc.get(p) != tb[p]])))

    man = {}
    for l in open(manifest, encoding="utf-8").read().splitlines():
        h, size, rest = l.split("  ", 2)
        man[rest.split("  <-  ")[0]] = (h, int(size))
    bad = 0
    for q, (h, size) in man.items():
        blob = git("cat-file", "blob", commit + ":" + q) if q in st else None
        if blob is None or sha(blob) != h or len(blob) != size:
            bad += 1; print("   differs from my manifest:", q)
    print("files of my staging manifest: %d | committed blobs that differ from it: %d" % (len(man), bad))
    rest = set(st) - set(man)
    print("commit paths outside my manifest: %d | by kind:" % len(rest),
          {k: sum(1 for q in rest if q.startswith(k)) for k in (EVREL + "/", REC, REP, "scripts/", "TurmiteLean/")})
    print("verbatim record blob sha ok:", sha(git("cat-file", "blob", commit + ":" + REC)) == REC_SHA)
    diff = 0
    for q in st:
        blob = git("cat-file", "blob", commit + ":" + q)
        try: disk = open(REPO + "/" + q, "rb").read()
        except OSError: disk = None
        if disk != blob:
            diff += 1; print("   blob differs from the file on disk:", q)
    print("committed blobs that differ from the files on disk:", diff, "of", len(st))

    inv = git("cat-file", "blob", commit + ":" + INV).decode().splitlines()
    ev_paths = sorted(q for q in st if q.startswith(EVREL + "/"))
    bad = 0; listed = set()
    for l in inv:
        h, size, rel = l.split(None, 2)
        listed.add(EVREL + "/" + rel)
        blob = git("cat-file", "blob", commit + ":" + EVREL + "/" + rel)
        if sha(blob) != h or len(blob) != int(size):
            bad += 1; print("   inventory line does not match the committed blob:", rel)
    others = set(ev_paths) - {INV}
    print("evidence files in the commit:", len(ev_paths), "| inventory lines:", len(inv), "| lines that do not match their blob:", bad,
          "| the inventory covers exactly the other evidence files:", listed == others)
    print("evidence bytes in the commit:", sum(len(git("cat-file", "blob", commit + ":" + q)) for q in ev_paths))
    modes = {}
    for q in st:
        modes[tc[q][0]] = modes.get(tc[q][0], 0) + 1
    print("modes of the commit's own entries:", modes)
    forb = [q for q in st if q.startswith("docs/") and q.endswith((".lean", ".olean", ".ilean", ".ndjson", ".DS_Store"))]
    print("committed files under docs with a Lean or build suffix (expect none):", len(forb), forb[:5])
    names = [q for q in st if re.search(r"untracked_check|/backups/", q)]
    print("committed paths whose name suggests a list of the author's untracked files (expect none):", names)


if __name__ == "__main__":
    main()
