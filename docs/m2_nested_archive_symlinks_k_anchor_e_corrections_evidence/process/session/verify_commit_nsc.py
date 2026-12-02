#!/usr/bin/env python3
"""Orchestrator (nested archive symlinks; corrections to the K and anchor E paper): read-only verification of the commit against my
own files.

usage: python3 -I verify_commit_nsc.py <commit> <my message file> <my path list> <my staging manifest>
Reads the commit object, its tree and its blobs with `git cat-file`, `git ls-tree` and `git diff-tree`, and the
scratch baseline list of the archive files; writes nothing. It checks: the one parent; the message (identical to my
file; the standing trailer lines); the commit's paths against my list (one modification, the focused driver's script,
and additions inside the authorised set); the modified script against the accepted digest and its mode; the INHERITED
PATHS against the parent's tree, entry by entry (mode and blob identity; exactly one differs); that no path was added
inside one of the 110 prior archive directories and that each of them holds the same entries as before; the
verifier, the other driver files and the Lean sources; my staged files against the committed blobs; the committed
blobs against the files on disk; the manifest against the other evidence files; the five focused outputs against the
base commit's blobs; modes and forbidden suffixes.
"""
import hashlib, re, subprocess, sys

REPO = "/Users/liamwelsh/Claude/turmite-lean"
SP = ("/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/"
      "d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad")
EVREL = "docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence"
BASE = "c03ea00f83c2d42f44735a39f07b6981ace8e0c4"
REC = "docs/m2_nested_archive_symlinks_k_anchor_e_corrections_instruction_verbatim.md"
REC_SHA = "e75de028812cca60691415d171aae0a9f978e1697295e3f6ff62c56a6634db3a"
REP = "docs/m2_nested_archive_symlinks_k_anchor_e_corrections_report.md"
MAN = EVREL + "/MANIFEST.sha256"
SCRIPT = "scripts/plateau_slide_failure/verify_plateau_slide_failure.sh"
SCRIPT_SHA = "8fc29649bba6bc778f36d3669d2d09c6a7c0866bc202957c2fdd82b5730edb9f"
OLD_FOCUSED = "docs/m2_focused_archive_guard_component_k_anchor_e_evidence/focused/"
FIVE = ["toolchain.txt", "plateau_slide_failure_kernel_identities.txt", "plateau_slide_failure_kernel_axiom_audit.txt",
        "plateau_slide_failure_kernel_declarations.txt", "plateau_slide_failure_theorem_statements.txt"]
OK_NEW = re.compile(r"^(docs/m2_nested_archive_symlinks_k_anchor_e_corrections_instruction_verbatim\.md"
                    r"|docs/m2_nested_archive_symlinks_k_anchor_e_corrections_report\.md"
                    r"|docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence/[A-Za-z0-9_./-]+)$")
UNCHANGED = ["scripts/verify_parity.sh", "scripts/verify_preserved_milestones.py",
             "scripts/plateau_slide_failure/KernelAudit.lean", "scripts/plateau_slide_failure/TheoremStatements.lean",
             "scripts/plateau_slide_failure/check_outputs.py", "scripts/plateau_slide_failure/expected_theorem_statements.txt",
             "TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean", "TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean",
             "lakefile.toml", "lake-manifest.json", "lean-toolchain", "AGENTS.md",
             "docs/m2_focused_archive_guard_component_k_anchor_e_report.md",
             "docs/m2_focused_archive_guard_component_k_anchor_e_evidence/README.md",
             "docs/m2_focused_archive_guard_component_k_anchor_e_evidence/MANIFEST.sha256"]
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
    print("parents:", parents, "| the one parent is the verified base commit:", parents == [BASE])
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
    print("status letters:", {k: sum(1 for v in st.values() if v == k) for k in sorted(set(st.values()))})
    mods = sorted(p for p, v in st.items() if v != "A")
    print("paths that are not additions:", mods, "| exactly the one modified script:", mods == [SCRIPT] and st.get(SCRIPT) == "M")
    bad = [p for p, v in st.items() if v == "A" and not OK_NEW.match(p)]
    print("added paths outside the authorised set:", len(bad)); [print("   NOT AUTHORISED:", v) for v in bad]
    print("paths under TurmiteLean (expect none):", sorted(p for p in st if p.startswith("TurmiteLean")))
    print("paths under scripts (expect the one script):", sorted(p for p in st if p.startswith("scripts/")))
    print("build files among the paths (expect none):", sorted(p for p in st if p.startswith(("lakefile", "lake-manifest", "lean-toolchain"))))

    tb, tc = tree(BASE), tree(commit)
    blob = git("cat-file", "blob", commit + ":" + SCRIPT)
    print("the modified script: committed blob sha256 equals the accepted version: %s | mode before %s, after %s | lines %d, bytes %d" % (
        sha(blob) == SCRIPT_SHA, tb[SCRIPT][0], tc[SCRIPT][0], blob.count(b"\n"), len(blob)))
    changed = sorted(p for p in tb if tc.get(p) != tb[p])
    print("tracked paths: base commit %d | this commit %d | added %d" % (len(tb), len(tc), len(set(tc) - set(tb))))
    print("inherited paths (every path of the base commit's tree): %d | present with the same mode and the same blob: %d | missing or different: %d %s" % (
        len(tb), len(tb) - len(changed), len(changed), changed[:5]))
    print("the only inherited path that differs is the one script, mode unchanged:", changed == [SCRIPT] and tc[SCRIPT][0] == tb[SCRIPT][0] and tc[SCRIPT][1] == "blob")
    print("paths of this commit that are not in the base commit's tree = the commit's additions:", set(tc) - set(tb) == {p for p, v in st.items() if v == "A"})
    for q in UNCHANGED:
        print("   %s: same mode and blob as in the base commit: %s" % (q, tb.get(q) is not None and tb.get(q) == tc.get(q)))

    # the 109 prior archive directories
    arch = [l.rstrip("\n").split("  ", 1)[1] for l in open(SP + "/baseline_nsc/archives_tracked.sha256", encoding="utf-8")]
    dirs = sorted(set("/".join(p.split("/")[:2]) for p in arch))
    under = lambda t: {p: v for p, v in t.items() if "/".join(p.split("/")[:2]) in set(dirs)}
    ub, uc = under(tb), under(tc)
    print("prior archive directories (from my baseline list): %d | files under them in the base commit: %d (baseline list %d) | in this commit: %d | identical entry for entry: %s" % (
        len(dirs), len(ub), len(arch), len(uc), ub == uc))
    inside = sorted(p for p, v in st.items() if "/".join(p.split("/")[:2]) in set(dirs))
    print("paths of the commit inside a prior archive directory (expect none):", len(inside), inside[:5])
    print("the new evidence folder is not one of them:", EVREL not in dirs)
    m6 = [p for p in tb if p.startswith("docs/m6_")]
    print("inherited paths under docs/m6_*: %d | of them changed: %d" % (len(m6), len([p for p in m6 if tc.get(p) != tb[p]])))
    lean = [p for p in tb if p.endswith(".lean") or p in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")]
    print("inherited Lean sources and build files: %d | of them changed: %d" % (len(lean), len([p for p in lean if tc.get(p) != tb[p]])))

    man = {}
    for l in open(manifest, encoding="utf-8").read().splitlines():
        h, size, rest = l.split("  ", 2)
        man[rest.split("  <-  ")[0]] = (h, int(size))
    badm = 0
    for q, (h, size) in man.items():
        b = git("cat-file", "blob", commit + ":" + q) if q in st else None
        if b is None or sha(b) != h or len(b) != size:
            badm += 1; print("   differs from my manifest:", q)
    print("files of my staging manifest: %d | committed blobs that differ from it: %d" % (len(man), badm))
    rest = set(st) - set(man)
    print("commit paths outside my manifest: %d | by kind:" % len(rest),
          {k: sum(1 for q in rest if q.startswith(k)) for k in (EVREL + "/", REC, REP, "scripts/")})
    print("verbatim record blob sha ok:", sha(git("cat-file", "blob", commit + ":" + REC)) == REC_SHA)
    diff = 0
    for q in st:
        b = git("cat-file", "blob", commit + ":" + q)
        try: disk = open(REPO + "/" + q, "rb").read()
        except OSError: disk = None
        if disk != b:
            diff += 1; print("   blob differs from the file on disk:", q)
    print("committed blobs that differ from the files on disk:", diff, "of", len(st))

    okfive = 0
    for f in FIVE:
        new = tc.get(EVREL + "/focused/" + f); old = tb.get(OLD_FOCUSED + f)
        good = new is not None and old is not None and new[2] == old[2]
        okfive += good
        if not good: print("   focused output not the base commit's blob:", f)
    foc = sorted(p for p in st if p.startswith(EVREL + "/focused/"))
    print("the five focused outputs: same blob as the base commit's files of the earlier archive: %d of %d | files under focused/ in the commit: %d" % (okfive, len(FIVE), len(foc)))

    inv = git("cat-file", "blob", commit + ":" + MAN).decode().splitlines()
    ev_paths = sorted(q for q in st if q.startswith(EVREL + "/"))
    badi = 0; listed = set()
    for l in inv:
        h, size, rel = l.split(None, 2)
        listed.add(EVREL + "/" + rel)
        b = git("cat-file", "blob", commit + ":" + EVREL + "/" + rel)
        if sha(b) != h or len(b) != int(size):
            badi += 1; print("   manifest line does not match the committed blob:", rel)
    others = set(ev_paths) - {MAN}
    print("evidence files in the commit:", len(ev_paths), "| manifest lines:", len(inv), "| lines that do not match their blob:", badi,
          "| the manifest covers exactly the other evidence files:", listed == others)
    print("evidence bytes in the commit:", sum(len(git("cat-file", "blob", commit + ":" + q)) for q in ev_paths))
    modes = {}
    for q in st:
        modes[tc[q][0]] = modes.get(tc[q][0], 0) + 1
    print("modes of the commit's own entries:", modes)
    forb = [q for q in st if q.startswith("docs/") and q.endswith((".lean", ".olean", ".ilean", ".ndjson", ".DS_Store", ".dmg", ".sparseimage"))]
    print("committed files under docs with a Lean, build or image suffix (expect none):", len(forb), forb[:5])
    names = [q for q in st if re.search(r"untracked_check|/backups/|/private/", q)]
    print("committed paths whose name suggests a list of the author's untracked files (expect none):", names)


if __name__ == "__main__":
    main()
