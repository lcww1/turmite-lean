"""Assemble the pinned two-paper Lean project in a fresh directory outside this checkout."""
import hashlib
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STUDIES = HERE.parent
COMPANION = STUDIES / "doubled-ant"


def source(path):
    part = path.parts[0]
    if part in {"LICENSE", "lean-toolchain", "TurmiteLean"}:
        return ROOT / path
    if part in {"EvenDilation", "EvenDilation.lean"}:
        return STUDIES / "even-dilation" / path
    if part in {"Redraw", "Redraw.lean"}:
        return STUDIES / "mirror-redraw" / path
    if part == "Corner":
        return STUDIES / "corner-counts" / path
    if part in {"Companion", "Companion.lean"} or (part == "checks" and path.suffix != ".lean"):
        return COMPANION / path
    if path.name in {"lakefile.toml", "lake-manifest.json", "replay.py"}:
        return HERE / "checks" / path
    return HERE / path


def prepare(out):
    if ROOT == out or ROOT in out.parents:
        raise SystemExit("Choose a fresh directory outside the repository.")
    manifest = HERE / "checks" / "INPUTS.sha256"
    files = {}
    for row in manifest.read_text().splitlines():
        digest, name = row.split("  ", 1)
        path = Path(name)
        if path.is_absolute() or ".." in path.parts or path in files:
            raise ValueError(name)
        src = source(path)
        if hashlib.sha256(src.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Input differs from the approved project: {src}")
        files[path] = src
    if len(files) != 89:
        raise SystemExit("Unexpected input count")
    out.mkdir()
    shutil.copyfile(manifest, out / manifest.name)
    for path, src in files.items():
        dest = out / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dest)
    shutil.copyfile(HERE / "evidence/standalone.log", out / "evidence/standalone.log")
    for folder in (HERE, COMPANION):
        for src in (folder / "verification").iterdir():
            if src.name == "README.md":
                continue
            dest = out / "verification" / src.name
            dest.parent.mkdir(exist_ok=True)
            if dest.exists() or not src.is_file():
                raise ValueError(src)
            shutil.copyfile(src, dest)
    print(f"Verified and staged {len(files)} pinned inputs in {out}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -B studies/mirror-half-plane/prepare.py NEW_DIRECTORY")
    prepare(Path(sys.argv[1]).resolve())
