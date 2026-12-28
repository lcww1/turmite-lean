"""Build the seven blank proofs in disposable scratch. See README for the parent."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess as sp

from check import HERE, LENGTHS, NS, PACKAGE, ROOT, TOOLCHAIN, check_grids, compiler, digest, generate, must, table


def prepare(work, parent):
    env = dict(os.environ, LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN=TOOLCHAIN)
    env.pop("LEAN_PATH", None)
    if parent:
        # Lean resolves a whole package from one search root. Keep the parent
        # read-only, with real directories in scratch for writing new modules.
        objects = work / "objects"
        for src in parent.rglob("*.olean"):
            dest = objects / src.relative_to(parent)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.symlink_to(src.resolve(strict=True))
        for mod in ("Grouping", "After61x38x55x48x42"):
            must((objects / NS / (mod + ".olean")).is_file(), mod)
    else:
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            shutil.copyfile(ROOT / name, work / name)
        shutil.copytree(ROOT / "TurmiteLean", work / "TurmiteLean")
        shutil.copyfile(HERE / "Grouping.lean", work / NS / "Grouping.lean")
        targets = [PACKAGE + "." + n for n in ("Grouping", "Ledger", "Horizontal")]
        sp.run(["lake", "build", *targets], cwd=work, env=env, check=True)
        objects = work / ".lake/build/lib/lean"
    env["LEAN_PATH"] = str(objects)
    return env, objects


def compile_one(work, env, objects, module, text):
    rel = Path(*module.split("."))
    src = Path("src") / rel.with_suffix(".lean")
    obj = objects / rel.with_suffix(".olean")
    must(not obj.exists() and not obj.is_symlink(), f"occupied output {obj}")
    obj.parent.mkdir(parents=True, exist_ok=True)
    (work / src).parent.mkdir(parents=True, exist_ok=True)
    (work / src).write_bytes(text.encode())
    print(module, flush=True)
    sp.run(["lean", "-j1", "-R", "src", "-o", obj, src], cwd=work, env=env, check=True)
    replay = sp.run(["leanchecker", "--verbose", module], cwd=work, env=env,
                    text=True, stdout=sp.PIPE, check=True)
    must(replay.stdout.splitlines() == ["replaying " + module], replay.stdout)
    print("replay", module, "exit", replay.returncode, flush=True)
    return obj


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="fresh scratch")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sample", action="store_true", help="only the first length-20 part")
    mode.add_argument("--case", type=int, choices=LENGTHS, help="only one full case")
    mode.add_argument("--parent-objects", type=Path, help="verified prior work/objects")
    args = parser.parse_args()
    data = generate()
    work = args.work.resolve()
    parent = args.parent_objects.resolve(strict=True) if args.parent_objects else None
    if parent and (work == parent or parent in work.parents):
        parser.error("scratch must be outside the parent")
    work.mkdir()
    env, objects = prepare(work, parent)
    if not args.sample:
        binary = compiler(work, "propose", ROOT / "scripts/single_right_classification/finite.cpp")
    for n, (row, parts, proposals, _) in data.items():
        if args.case and args.case != n:
            continue
        if not args.sample:
            check_grids(work, binary, row, proposals)
        for _, short, text, _, _ in parts:
            obj = compile_one(work, env, objects, PACKAGE + "." + short, text)
            if args.sample:
                actual = digest(obj.read_bytes())
                first = table("modules.csv")[0]
                must(first["module"] == PACKAGE + "." + short, "sample module")
                print("Sample object SHA-256", actual)
                print("Matches archived object", actual == first["archived_olean_sha256"])
                return
    if parent:
        compile_one(work, env, objects, "AfterSeven", (HERE / "AfterSeven.lean").read_text())
        shutil.copyfile(HERE / "Audit.lean", work / "Audit.lean")
        sp.run(["lean", "-j1", "Audit.lean"], cwd=work, env=env, check=True)


if __name__ == "__main__":
    main()
