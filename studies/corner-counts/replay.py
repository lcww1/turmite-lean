"""Reassemble the approved Lean project from the checkout and run both replays."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
CHECKS = HERE / "checks"


def source(name):
    path = Path(name)
    if path.is_absolute() or ".." in path.parts:
        raise ValueError(name)
    if path.parts[0] != "project":
        return CHECKS / path
    sub = path.relative_to("project")
    part = sub.parts[0]
    if part in ("TurmiteLean", "lean-toolchain", "LICENSE"):
        return REPO / sub
    if part in ("EvenDilation", "EvenDilation.lean"):
        return HERE.parent / "even-dilation" / sub
    if part in ("Corner", "Corner.lean"):
        return HERE / sub
    return CHECKS / sub


def replay(out):
    inputs = out / "inputs"
    inputs.mkdir()
    manifest = CHECKS / "INPUTS.sha256"
    shutil.copyfile(manifest, inputs / manifest.name)
    for entry in manifest.read_text().splitlines():
        digest, name = entry.split("  ", 1)
        src = source(name)
        if hashlib.sha256(src.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Input differs from the approved project: {src}")
        dest = inputs / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dest)
    print("Verified the approved project inputs.", flush=True)
    build = out / "build"
    subprocess.run([sys.executable, "-B", "-u", str(inputs / "replay.py"), str(build)],
                   cwd=inputs, check=True)
    for name in ("entries.txt", "axioms.txt"):
        if (build / name).read_bytes() != (HERE / "data" / name).read_bytes():
            raise SystemExit(f"Unexpected {name}")
    os.environ["TMPDIR"] = str(build / "tmp")
    for script, expected in (("check.py", CHECKS / "results.txt"),
                             ("article.py", HERE / "data/article.txt")):
        log = out / expected.name
        print("Running", script, flush=True)
        with log.open("wb") as stream:
            subprocess.run([sys.executable, "-B", str(CHECKS / script)], cwd=out,
                           stdout=stream, check=True)
        if log.read_bytes() != expected.read_bytes():
            raise SystemExit(f"Unexpected result in {log}")
    print("Axiom reports, 33 walks, 1,512 catalogue comparisons and article checks matched.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        with tempfile.TemporaryDirectory(prefix="corner-counts-") as directory:
            replay(Path(directory))
    elif len(sys.argv) == 2:
        work = Path(sys.argv[1]).resolve()
        if work == REPO or REPO in work.parents:
            raise SystemExit("Choose a new directory outside the checkout")
        work.mkdir()
        replay(work)
    else:
        raise SystemExit("usage: python3 -B replay.py [NEW_DIRECTORY]")
