"""Verify an existing set of archived objects. For a source rebuild use build.py."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import zipfile

from check import HERE, PACKAGE, TOOLCHAIN, generate, must, table


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as file:
        for data in iter(lambda: file.read(2097152), b""):
            h.update(data)
    return h.hexdigest()


def inputs(prior):
    csv_path = prior / "parents.csv"
    zip_path = prior / "modules.zip"
    must(sha(csv_path) == "5140ced8d45d6d0c7518fcb23958e36b7ec1f8434bc7acf94d6d86ff3efe0d7b",
         "parent table")
    must(sha(zip_path) == "99b0c4433e9fabeb14e464ff8b7afb6b92bb44764d681f7366d7d5d14e803598",
         "five-case receipts")
    with csv_path.open() as file:
        hashes = {row["module"]: row["object_sha256"] for row in csv.DictReader(file)}
    with zipfile.ZipFile(zip_path) as z:
        for name in z.namelist():
            # The two length-23 timing experiments are outside the reduction.
            if name.endswith(".json") and name not in ("Dense16384.json", "Dense32768.json"):
                row = json.loads(z.read(name))
                key, value = row["module"], row["object_sha256"]
                must(hashes.setdefault(key, value) == value, key)
    must(len(hashes) == 2466, "prior count")
    for row in table("modules.csv"):
        hashes[row["module"]] = row["archived_olean_sha256"]
    must(len(hashes) == 3621, "joint count")
    return hashes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--objects", type=Path, required=True, help="archived library root")
    parser.add_argument("--prior", type=Path, required=True, help="five-case evidence directory")
    parser.add_argument("--work", type=Path, required=True, help="new scratch directory")
    parser.add_argument("--all", action="store_true", help="also replay the 1,155 case modules")
    args = parser.parse_args()
    generate()
    work = args.work.resolve()
    root = args.objects.resolve(strict=True)
    must(root not in work.parents, "scratch must be outside the archive")
    work.mkdir()
    objects = work / "objects"
    for name, expected in inputs(args.prior).items():
        rel = Path(*name.split(".")).with_suffix(".olean")
        src = (root / rel).resolve(strict=True)
        must(sha(src) == expected, name)
        dst = objects / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.symlink_to(src)
    print("Verified all 2,466 prior and 1,155 case objects.", flush=True)
    env = dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN, LEAN_NUM_THREADS="1", LEAN_PATH=str(objects))

    def run(*args):
        return sp.run(args, cwd=work, env=env, check=True, text=True, stdout=sp.PIPE)

    def replay(name):
        # Lean can import symlinks, but leanchecker discovers targets by
        # walking regular files. Materialize only the requested target.
        dst = objects / Path(*name.split(".")).with_suffix(".olean")
        source = dst.readlink() if dst.is_symlink() else None
        if source is not None:
            dst.unlink()
            shutil.copyfile(source, dst)
        try:
            result = run("leanchecker", "--verbose", name)
            must(result.stdout.splitlines() == ["replaying " + name], result.stdout)
            print("replay", name, "exit", result.returncode, flush=True)
        finally:
            if source is not None:
                dst.unlink()
                dst.symlink_to(source)

    print(run("lean", "--version").stdout.strip(), flush=True)
    replay(PACKAGE + ".After61x38x55x48x42")
    if args.all:
        for row in table("modules.csv"):
            replay(row["module"])
    for name in ("AfterSeven.lean", "Audit.lean"):
        shutil.copyfile(HERE / name, work / name)
        print(sha(work / name), name, flush=True)
    built = run("lean", "-j1", "-o", objects / "AfterSeven.olean", "AfterSeven.lean")
    print(built.stdout, "build exit", built.returncode, flush=True)
    replay("AfterSeven")
    audit = run("lean", "-j1", "Audit.lean")
    must(audit.stdout == (HERE / "axioms.txt").read_text(), "unexpected axiom report")
    print("Matched all 27 axiom reports. Audit exit", audit.returncode, flush=True)


if __name__ == "__main__":
    main()
