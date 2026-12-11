#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): read-only verification of the commit against my own files.

usage: python3 -I verify_commit_neh.py <commit> <my message file> <the placed-tree rows file: mode TAB blob TAB path, one line per milestone file>

Reads the commit object, its tree and its blobs with `git cat-file`, `git ls-tree` and `git diff-tree`, and the
scratch baseline lists; writes nothing. It checks: the one parent; the message (identical to my file; the standing
trailer lines); the commit's paths (exactly the rows' paths, all added, no modification); the INHERITED PATHS against the
parent's tree, entry by entry (mode and blob identity); the archive directories; the frozen M6 files, the Lean
sources, the toolchain and dependency files, the scripts; the committed blobs against the rows of the placed-tree
comparison, against the accepted digests and against the files on disk; the author's untracked files by count and
digest (no name printed); remote branches and tags."""
import hashlib, subprocess, sys

REPO = "/Users/liamwelsh/Claude/turmite-lean"
SP = "/private/tmp/claude-501/s/287161708042/scratchpad"
BASE = "0145710df90a1a7da935e727d1d2a663ade05bcd"
GRAND = "de9e66fe2d18c6b47dfeeffcb2a1b62f6803e509"
REC = "docs/m2_north_edge_history_shortest_gap_instruction_verbatim.md"
FROZEN_FILE = SP + "/review_neh/frozen_eight.sha256"
_fz = dict((l.rstrip("\n").split("  ", 1)[1], l.split("  ", 1)[0]) for l in open(FROZEN_FILE, encoding="utf-8"))
REC_SHA = _fz.pop(REC)
MODULES = _fz
assert sorted(MODULES) == sorted(["TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean", "TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean", "scripts/plateau_north_edge_history/KernelAudit.lean", "scripts/plateau_north_edge_history/TheoremStatements.lean", "scripts/plateau_north_edge_history/check_outputs.py", "scripts/plateau_north_edge_history/expected_theorem_statements.txt", "scripts/plateau_north_edge_history/verify_plateau_north_edge_history.sh"]), sorted(MODULES)
EV = "docs/m2_north_edge_history_shortest_gap_evidence/"
BEV = "docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence/"
BREP = "docs/m2_all_gap_visit_criterion_next_lap_sharing_report.md"
STD44 = set()
UNTRACKED_DIGEST = "e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c"
TRAILERS = [
    "Attribution: Written by a Claude Opus 5.5 subagent at max effort under a brief from, and reviewed by, the orchestrating Claude Fable 5.2 session.",
    "",
    "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
    "Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>",
]


def git(*args):
    return subprocess.run(["git", "--no-optional-locks", "-C", REPO, *args], check=True, capture_output=True).stdout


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
    commit, msgfile, rowsfile = sys.argv[1:4]
    full = git("rev-parse", commit).decode().strip()
    print("commit:", full, "| HEAD:", git("rev-parse", "HEAD").decode().strip(), "| branch:", git("branch", "--show-current").decode().strip())
    raw = git("cat-file", "commit", commit)
    head, _, message = raw.partition(b"\n\n")
    parents = [l.split()[1].decode() for l in head.split(b"\n") if l.startswith(b"parent ")]
    print("parents:", parents, "| the one parent is the verified baseline commit:", parents == [BASE])
    gp = [l.split()[1].decode() for l in git("cat-file", "commit", BASE).split(b"\n\n")[0].split(b"\n") if l.startswith(b"parent ")]
    print("the baseline's own parent:", gp, "| as the commission states:", gp == [GRAND])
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
    rows = {}
    for l in open(rowsfile, encoding="utf-8").read().splitlines():
        mode, blob, path = l.split("\t", 2)
        rows[path] = (mode, blob)
    letters = sorted(set(st.values()))
    print("paths in the commit:", len(st), "| status letters:", letters, "| exactly the paths of my rows file, all added:", set(st) == set(rows) and letters == ["A"])
    tops = {}
    for p in st:
        k = p if not p.startswith(EV) else EV + (p[len(EV):].split("/")[0] + "/" if "/" in p[len(EV):] else "(files at its top level)")
        tops[k] = tops.get(k, 0) + 1
    for k in sorted(tops):
        print("   %5d  %s" % (tops[k], k))
    print("modes of the added entries:", sorted(set(rows[p][0] for p in rows)), "| added paths ending in .lean:", sorted(p for p in st if p.endswith(".lean")))
    print("added paths ending in .olean, .ilean or .ndjson (expect none):", [p for p in st if p.endswith((".olean", ".ilean", ".ndjson"))], "| added .lean paths under docs/ (expect none):", [p for p in st if p.startswith("docs/") and p.endswith(".lean")])

    tb, tc = tree(BASE), tree(commit)
    ENDS = ("kernel_axiom_audit.txt", "kernel_declarations.txt", "kernel_identities.txt", "theorem_statements.txt")
    global STD44
    STD44 = set(BEV + n for n in ["toolchain.txt"] + [p + s for p in ("", "highways_", "plateau_", "plateau_separation_", "plateau_first_contact_",
                "plateau_terminal_sliding_") for s in ("kernel_axiom_audit.txt", "theorem_statements.txt")] + ["plateau_terminal_sliding_kernel_identities.txt"])
    for sub, stem in (("focused_f2_f3/", "plateau_slide_failure"), ("focused_top_right_cell/", "plateau_top_right_cell"),
                      ("focused_lower_row_separation/", "plateau_lower_row_separation"), ("focused_south_support_side/", "plateau_south_support_side"),
                      ("focused_first_contact_visit_count/", "plateau_first_contact_visit_count"),
                      ("focused/", "plateau_all_gap_sharing")):
        STD44 |= set(BEV + sub + n for n in ["toolchain.txt"] + [stem + "_" + e for e in ENDS])
    assert len(STD44) == 44
    changed = sorted(p for p in tb if tc.get(p) != tb[p])
    print("tracked paths: baseline %d | this commit %d | added %d" % (len(tb), len(tc), len(set(tc) - set(tb))))
    print("inherited paths (every path of the baseline's tree): %d | present with the same mode and the same blob: %d | missing or different: %d %s" % (
        len(tb), len(tb) - len(changed), len(changed), changed[:5]))
    print("paths of this commit that are not in the baseline's tree = the paths of my rows file:", set(tc) - set(tb) == set(rows))

    arch = [l.rstrip("\n").split("  ", 1)[1] for l in open(SP + "/baseline_neh/archives_tracked.sha256", encoding="utf-8")]
    dirs = set("/".join(p.split("/")[:2]) for p in arch)
    under = lambda t: {p: v for p, v in t.items() if "/".join(p.split("/")[:2]) in dirs}
    ub, uc = under(tb), under(tc)
    print("archive directories (my baseline list): %d | files under them in the baseline: %d (baseline list %d) | in this commit: %d | identical entry for entry: %s" % (
        len(dirs), len(ub), len(arch), len(uc), ub == uc))
    inside = sorted(p for p in st if "/".join(p.split("/")[:2]) in dirs)
    print("paths of the commit inside an archive directory (expect none):", len(inside), inside[:5])
    groups = (("paths under docs/m6_*", lambda p: p.startswith("docs/m6_")),
              ("Lean sources (*.lean)", lambda p: p.endswith(".lean")),
              ("toolchain and dependency files (lean-toolchain, lakefile.toml, lake-manifest.json)", lambda p: p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")),
              ("files under scripts/", lambda p: p.startswith("scripts/")),
              ("files under docs/ outside the archive directories", lambda p: p.startswith("docs/") and "/".join(p.split("/")[:2]) not in dirs),
              ("AGENTS.md", lambda p: p == "AGENTS.md"),
              ("the paper audit that the commission names and its record (two docs/m2_*.md files)",
               lambda p: p in ("docs/m2_strict_gap_visit_forcing_audit.md",
                               "docs/m2_strict_gap_visit_forcing_instruction_verbatim.md")),
              ("the last Lean round's report (docs/m2_all_gap_visit_criterion_next_lap_sharing_report.md) and its verbatim record",
               lambda p: p in (BREP, BREP.replace("_report.md", "_instruction_verbatim.md"))),
              ("the evidence folder that the commission names for the 44 outputs (%s)" % BEV, lambda p: p.startswith(BEV)),
              ("   of it: its manifest MANIFEST.sha256", lambda p: p == BEV + "MANIFEST.sha256"),
              ("   of it: the control files under subagent/controls/", lambda p: p.startswith(BEV + "subagent/controls/")),
              ("   of it: the 44 standard outputs (14 at its root, 5 in each of six focused folders)", lambda p: p in STD44),
              ("the accepted modules' directories TurmiteLean/Highways/PlateauSouthSupportSide/, PlateauFirstContactVisitCount/ and PlateauAllGapSharing/",
               lambda p: p.startswith(("TurmiteLean/Highways/PlateauSouthSupportSide/", "TurmiteLean/Highways/PlateauFirstContactVisitCount/", "TurmiteLean/Highways/PlateauAllGapSharing/"))),
              ("the model driver scripts/plateau_all_gap_sharing/ (five files)", lambda p: p.startswith("scripts/plateau_all_gap_sharing/")))
    for name, f in groups:
        g = [p for p in tb if f(p)]
        print("   %s: %d inherited | changed in this commit: %d" % (name, len(g), len([p for p in g if tc.get(p) != tb[p]])))

    print("rows of my placed-tree comparison: %d | the commit's entries for them equal the rows (mode and blob): %s" % (
        len(rows), set(rows) == set(st) and all(tc[p][0] == rows[p][0] and tc[p][2] == rows[p][1] for p in rows)))
    same = 0
    for q in sorted(st):
        b = git("cat-file", "blob", commit + ":" + q)
        try: disk = open(REPO + "/" + q, "rb").read()
        except OSError: disk = None
        same += disk == b
        if not q.startswith(EV):
            print("   %s: mode %s | blob %s | %d lines, %d bytes | sha256 %s | equals the file on disk: %s" % (
                q, tc[q][0], tc[q][2], b.count(b"\n"), len(b), sha(b), disk == b))
    print("committed blobs equal to the files on disk: %d of %d" % (same, len(st)))
    print("the record's blob has the digest of the file I placed:", sha(git("cat-file", "blob", commit + ":" + REC)) == REC_SHA)
    for m in sorted(MODULES):
        print("the blob of %s has the frozen digest:" % m, sha(git("cat-file", "blob", commit + ":" + m)) == MODULES[m])

    others = [n for n in git("ls-files", "--others", "--exclude-standard", "-z").decode().split("\0") if n]
    prev = [l.rstrip("\n") for l in open(SP + "/baseline_neh/untracked.sha256", encoding="utf-8")]
    prevnames = [l.split("  ", 1)[1] for l in prev]
    cur = []
    for n in prevnames:
        try: h = sha(open(REPO + "/" + n, "rb").read())
        except OSError: h = "MISSING"
        cur.append("%s  %s" % (h, n))
    text = "".join(l + "\n" for l in cur)
    print("untracked files now: %d | the same set of names as my baseline list: %s | re-hashed list sha256 %s | equals the commission's digest: %s" % (
        len(others), set(others) == set(prevnames), sha(text.encode()), sha(text.encode()) == UNTRACKED_DIGEST))
    # Privacy counts on the committed blobs (counts only; no name is printed). Three kinds of key: (1) the exact
    # repository-relative path of one of the author's untracked files; (2) the exact name of one of the author's
    # untracked status entries that holds a slash or a dot (a path or a file name); (3) for an entry that is a bare
    # directory word, that word followed by a slash and a name character (a path under it). Base names alone are
    # not keys: the author's files include copies whose base names are ordinary file names of this repository.
    import re
    status = [l for l in git("status", "--porcelain").decode().splitlines()]
    entries = [l[3:].rstrip("/") for l in status if l.startswith("?? ") and l[3:].rstrip("/") not in st and not any(p.startswith(l[3:]) for p in st)]
    k1 = [n.encode() for n in set(prevnames)]
    k2 = [e.encode() for e in entries if "/" in e or "." in e]
    k3 = [re.compile(re.escape(e.encode()) + rb"/[A-Za-z0-9_]") for e in entries if "/" not in e and "." not in e]
    h1 = h2 = h3 = 0
    for q in sorted(st):
        b = git("cat-file", "blob", commit + ":" + q)
        h1 += sum(b.count(k) for k in k1)
        h2 += sum(b.count(k) for k in k2)
        h3 += sum(len(r.findall(b)) for r in k3)
    print("the author's untracked status entries: %d (keys: %d paths or file names, %d bare directory words)" % (len(entries), len(k2), len(k3)))
    print("in the committed files: exact paths of the author's untracked files: %d | exact names of the author's untracked entries: %d | paths under a bare directory entry of the author's: %d (expect 0, 0, 0)" % (h1, h2, h3))
    print("status entries: %d | of them not untracked: %d" % (len(status), len([l for l in status if not l.startswith("??")])))
    print("staged entries:", len([l for l in git("diff", "--cached", "--name-only", "-z").split(b"\0") if l]))
    for c, name in ((full, "this commit"), (BASE, "0145710d"), (GRAND, "de9e66fe"), ("0a9680affec2892970485187bed6015164346875", "0a9680af"), ("91357a8bafa38c51d3ad9a3112c0713e6395fc02", "91357a8b"), ("45687bc3426a63e9bbf700f2364a5ff0c5381ea6", "45687bc3"), ("1084a422924579ab3e9b03bb0c242cd0d50d0721", "1084a422"), ("487ffcd11f38bab625d25d65bd7c666d5d6701fd", "487ffcd1"), ("7a95453df0f53d9198a1a13a4c63502d37d3c60f", "7a95453d"), ("d1a25f270b56f988d84e54ae7ff584ecab3006e4", "d1a25f27"), ("0b4e7273aab33e7ae6c0e531bb8128e4a28eac67", "0b4e7273"), ("63bfd4437c6694ab72dbea663298bc610b8e2cb2", "63bfd443"), ("77ae97f66a7d4623e5ff72fc4132260f386ae74f", "77ae97f6"), ("c03ea00f83c2d42f44735a39f07b6981ace8e0c4", "c03ea00f"), ("b6363a65edbba1b33ecfabc65a33be55ebb675a9", "b6363a65")):
        r = [l for l in git("branch", "-r", "--contains", c).decode().splitlines() if l.strip()]
        print("remote branches containing %s: %d" % (name, len(r)))
    print("tags: %d | tags pointing at this commit: %d" % (len(git("tag").decode().split()), len(git("tag", "--points-at", full).decode().split())))
    print("reflog entries of HEAD mentioning amend or rebase since the branch was made (expect 0):",
          len([l for l in git("reflog", "-20", "--format=%gs").decode().splitlines()[:3] if "amend" in l or "rebase" in l]))


if __name__ == "__main__":
    main()
