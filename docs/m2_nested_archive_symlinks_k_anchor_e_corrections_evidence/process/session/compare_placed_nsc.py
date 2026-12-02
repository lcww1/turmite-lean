#!/usr/bin/env python3
"""Orchestrator (nested archive symlinks; corrections to the K and anchor E paper): read-only comparison of the
PLACED WORKING TREE with the parent commit by Git path, mode and blob, made before anything is staged.

usage: python3 -I compare_placed_nsc.py <path list for the commit> <new output file in scratch>

For every path of the parent's tree (git ls-tree -r) and every path of the list, the blob id that `git add` would
store is computed with `git hash-object --stdin-paths` (no -w: no object is written; the index is not touched) and
the Git mode is derived from the file on disk (regular file: 100755 if its owner-execute bit is set, else 100644;
symbolic link: 120000, blob of the link text). The output file gets one line per path that is new or differs from
the parent: "mode<TAB>blob<TAB>path" (for the later comparison with the index and with the commit's tree).
Reads the repository and the scratch baseline list of the archive files; writes only the output file."""
import hashlib, os, stat, subprocess, sys

REPO = "/Users/liamwelsh/Claude/turmite-lean"
SP = ("/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/"
      "d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad")
BASE = "c03ea00f83c2d42f44735a39f07b6981ace8e0c4"
EV = "docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence"
REP = "docs/m2_nested_archive_symlinks_k_anchor_e_corrections_report.md"
REC = "docs/m2_nested_archive_symlinks_k_anchor_e_corrections_instruction_verbatim.md"
SCRIPT = "scripts/plateau_slide_failure/verify_plateau_slide_failure.sh"
AUTHOR = ("backups/", "docs/postrelease_")


def git(*args, data=None):
    return subprocess.run(["git", "--no-optional-locks", "-C", REPO, *args], check=True, capture_output=True, input=data).stdout


def main():
    listfile, out = sys.argv[1], sys.argv[2]
    assert not out.startswith(REPO) and not os.path.exists(out)
    print("parent:", git("rev-parse", BASE).decode().strip(), "| HEAD:", git("rev-parse", "HEAD").decode().strip(),
          "| core.filemode:", git("config", "--get", "core.filemode").decode().strip() or "(unset)")
    print("staged entries now (expect 0):", len([l for l in git("diff", "--cached", "--name-only", "-z").split(b"\0") if l]))
    parent = {}
    for l in git("ls-tree", "-r", "-z", BASE).decode().split("\0"):
        if l:
            meta, path = l.split("\t", 1)
            mode, kind, blob = meta.split()
            parent[path] = (mode, kind, blob)
    kinds = {}
    for m, k, b in parent.values():
        kinds[(m, k)] = kinds.get((m, k), 0) + 1
    print("parent tree: %d paths | by mode and kind: %s" % (len(parent), {"%s %s" % k: v for k, v in sorted(kinds.items())}))
    want = [l.rstrip("\n") for l in open(listfile, encoding="utf-8") if l.strip()]
    assert len(set(want)) == len(want)
    new = sorted(p for p in want if p not in parent)
    listed_old = sorted(p for p in want if p in parent)
    print("path list: %d paths | of them in the parent's tree: %d %s | new: %d" % (len(want), len(listed_old), listed_old, len(new)))

    # the working tree: mode and blob of every parent path and every new path
    allp = sorted(set(parent) | set(new))
    missing, links, odd = [], [], []
    regular = []
    wmode = {}
    for p in allp:
        q = REPO + "/" + p
        try:
            st = os.lstat(q)
        except OSError:
            missing.append(p); continue
        if stat.S_ISLNK(st.st_mode):
            links.append(p); wmode[p] = "120000"
        elif stat.S_ISREG(st.st_mode):
            regular.append(p); wmode[p] = "100755" if st.st_mode & 0o100 else "100644"
        else:
            odd.append(p)
    ids = git("hash-object", "--stdin-paths", data=("\n".join(regular) + "\n").encode()).decode().split()
    assert len(ids) == len(regular)
    wblob = dict(zip(regular, ids))
    for p in links:
        t = os.readlink(REPO + "/" + p).encode()
        wblob[p] = hashlib.sha1(b"blob %d\0" % len(t) + t).hexdigest()
    print("paths examined on disk: %d | regular files hashed with git hash-object: %d | symbolic links: %d | missing: %d %s | neither file nor link: %d %s" % (
        len(allp), len(regular), len(links), len(missing), missing[:5], len(odd), odd[:5]))

    differ = sorted(p for p in parent if p in wblob and (wmode[p], wblob[p]) != (parent[p][0], parent[p][2]))
    same = sum(1 for p in parent if p in wblob and (wmode[p], wblob[p]) == (parent[p][0], parent[p][2]))
    print("inherited paths (every path of the parent's tree): %d | on disk with the same mode and the same blob: %d | different: %d | missing (deleted or renamed): %d" % (
        len(parent), same, len(differ), len([p for p in missing if p in parent])))
    for p in differ:
        print("   DIFFERS: %s | mode %s -> %s | blob %s -> %s" % (p, parent[p][0], wmode[p], parent[p][2], wblob[p]))
    print("the only inherited path that differs is the focused driver, mode unchanged:", differ == [SCRIPT] and wmode[SCRIPT] == parent[SCRIPT][0])
    newmodes = {}
    for p in new:
        newmodes[wmode.get(p)] = newmodes.get(wmode.get(p), 0) + 1
    ev = [p for p in new if p.startswith(EV + "/")]
    print("new paths: %d | modes: %s | the report: %s | the commission's record: %s | files of the evidence folder: %d | any other: %d" % (
        len(new), newmodes, REP in new, REC in new, len(ev), len(new) - len(ev) - (REP in new) - (REC in new)))
    lean_new = [p for p in new if p.endswith(".lean")]
    print("new paths ending in .lean (expect 0): %d %s" % (len(lean_new), lean_new[:3]))

    # nothing else is new or changed in the working tree
    others = [n for n in git("ls-files", "--others", "--exclude-standard", "-z").decode().split("\0") if n]
    mine = sorted(n for n in others if not n.startswith(AUTHOR))
    print("untracked files that are not the author's: %d | exactly the new paths of the list: %s | untracked files of the author (count only): %d" % (
        len(mine), mine == new, len(others) - len(mine)))
    changed = sorted(n for n in git("diff", "--name-only", "-z", BASE).decode().split("\0") if n)
    print("tracked files that git diff reports as changed against the parent: %s" % changed)

    # the earlier archive directories, the frozen M6 files, the Lean sources and the build files
    arch = [l.rstrip("\n").split("  ", 1)[1] for l in open(SP + "/baseline_nsc/archives_tracked.sha256", encoding="utf-8")]
    dirs = set("/".join(p.split("/")[:2]) for p in arch)
    inside = [p for p in new if "/".join(p.split("/")[:2]) in dirs]
    under = [p for p in parent if "/".join(p.split("/")[:2]) in dirs]
    print("earlier archive directories (my baseline list): %d | tracked files under them in the parent: %d (baseline list %d) | of them different on disk: %d | new paths inside one of them (expect 0): %d %s | the new evidence folder is not one of them: %s" % (
        len(dirs), len(under), len(arch), len([p for p in under if p in differ or p in missing]), len(inside), inside[:5], EV not in dirs))
    groups = (("paths under docs/m6_*", lambda p: p.startswith("docs/m6_")),
              ("Lean sources (*.lean)", lambda p: p.endswith(".lean")),
              ("toolchain and dependency files (lean-toolchain, lakefile.toml, lake-manifest.json)", lambda p: p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")),
              ("files under scripts/", lambda p: p.startswith("scripts/")),
              ("files under docs/ outside the 110 archive directories", lambda p: p.startswith("docs/") and "/".join(p.split("/")[:2]) not in dirs))
    for name, f in groups:
        g = [p for p in parent if f(p)]
        print("   %s: %d inherited | different or missing on disk: %d %s" % (name, len(g), len([p for p in g if p in differ or p in missing]), [p for p in g if p in differ or p in missing][:3]))

    rows = ["%s\t%s\t%s\n" % (wmode[p], wblob[p], p) for p in sorted(set(new) | set(differ)) if p in wblob]
    text = "".join(rows)
    with open(out, "x", encoding="utf-8") as f:
        f.write(text)
    print("written: %s (%d lines: the new paths and the differing ones, with the mode and the blob id that the commit is to hold; sha256 %s)" % (
        out.replace(SP, "SP"), len(rows), hashlib.sha256(text.encode()).hexdigest()))


if __name__ == "__main__":
    main()
