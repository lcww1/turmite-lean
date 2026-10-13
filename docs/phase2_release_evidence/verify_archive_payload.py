"""Verify the explicit Phase II release payload without changing Git or files.

The machine index's own digest must be supplied separately. All other file
digests are read from that index. Use working, staged or committed mode.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess


INDEX = "docs/phase2_closure_evidence/archive_payload_manifest.json"
ARCHIVE = "c47a5eae91281790758b73ae1269d6a3f1386300"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--mode", choices=["working", "staged", "committed"], required=True)
    parser.add_argument("--expected-index-sha256", required=True)
    parser.add_argument("--commit", default="HEAD")
    args = parser.parse_args()
    root = args.root.resolve()

    def git(*command):
        return subprocess.check_output(["git", "--no-optional-locks", *command], cwd=root)

    def names(data):
        return [value.decode() for value in data.split(b"\0") if value]

    def digest(data):
        return hashlib.sha256(data).hexdigest()

    def read(path):
        if args.mode == "working":
            return (root / path).read_bytes()
        if args.mode == "staged":
            return git("show", ":" + path)
        return git("show", args.commit + ":" + path)

    index_bytes = read(INDEX)
    assert digest(index_bytes) == args.expected_index_sha256, "Machine index digest mismatch"
    manifest = json.loads(index_bytes)
    rows = {row["path"]: row for row in manifest["files"]}
    assert len(rows) == len(manifest["files"]) == manifest["expected_tree_count"]
    assert len(set(manifest["stage_paths"])) == manifest["expected_staged_count"]
    if args.mode == "working":
        actual = names(git("ls-files", "-z")) + names(git("ls-files", "--others", "--exclude-standard", "-z"))
    elif args.mode == "staged":
        actual = names(git("ls-files", "-z"))
        changes = names(git("diff", "--cached", "--name-only", "-z"))
        assert set(changes) == set(manifest["stage_paths"])
        assert len(changes) == manifest["expected_staged_count"]
        subprocess.run(["git", "--no-optional-locks", "diff", "--cached", "--check"], cwd=root, check=True)
    else:
        actual = names(git("ls-tree", "-r", "--name-only", "-z", args.commit))
    assert len(actual) == len(set(actual)) == len(rows) and set(actual) == set(rows), "Payload path set mismatch"
    for path, row in rows.items():
        expected = args.expected_index_sha256 if path == INDEX else row["sha256"]
        assert expected and digest(read(path)) == expected, "Payload hash mismatch: " + path
    inherited = names(git("ls-tree", "-r", "--name-only", "-z", ARCHIVE))
    assert len(inherited) == manifest["inherited_tracked_count"] == 106
    for path in inherited:
        assert read(path) == git("show", ARCHIVE + ":" + path), "Changed A–C2 blob: " + path
    print(json.dumps({"status": "PASS", "mode": args.mode,
                      "tree_files": len(rows), "explicit_additions": manifest["expected_staged_count"],
                      "inherited_files_preserved": 106, "index_sha256": args.expected_index_sha256}, sort_keys=True))


if __name__ == "__main__":
    main()
