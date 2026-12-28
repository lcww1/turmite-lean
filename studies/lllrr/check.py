"""Rebuild Miller's pinned development and check the LLLRR bridge in isolation."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

PIN = "281f753996d91165139c4d9750fe4defdf0fe660"
URL = "https://github.com/josh150/rrrll-finite-starts.git"
HERE = Path(__file__).resolve().parent
STUDIES = HERE.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(root, *cmd, capture=False, **kw):
    return subprocess.run(cmd, cwd=root, check=True, stdout=subprocess.PIPE if capture else None,
                          **kw).stdout


def upstream(root, reuse):
    if not reuse:
        run(root.parent, "git", "clone", "--no-checkout", URL, str(root))
        run(root, "git", "checkout", "--detach", PIN)
    if run(root, "git", "rev-parse", "HEAD", capture=True).decode().strip() != PIN:
        raise ValueError("Wrong RRRLL revision")
    if run(root, "git", "status", "--porcelain", capture=True):
        raise ValueError("Dirty RRRLL checkout")
    for line in (root / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
            raise ValueError(name)
    if reuse:
        run(root, "lake", "build", "Growth")
    else:
        run(root, "lake", "exe", "cache", "get")
        run(root, "sh", "replay.sh")


def local(root, miller):
    base = STUDIES / "coverage"
    powers = STUDIES / "short-powers"
    trips = STUDIES / "return-excursions"
    shutil.copytree(base / "TurmiteLean", root / "TurmiteLean")
    shutil.copytree(powers / "Memory", root / "TurmiteLean/Highways/Memory")
    for src in (miller / "lean-toolchain", powers / "Power.lean", powers / "Mirrors.lean",
                trips / "Fork.lean", trips / "Return.lean", trips / "Wide.lean", trips / "Results.lean"):
        shutil.copyfile(src, root / src.name)
    (root / "lakefile.toml").write_text((base / "lakefile.toml").read_text() + """
[[lean_lib]]
name = "Excursions"
roots = ["Power", "Mirrors", "Fork", "Return", "Wide", "Results"]
""")
    run(root, "lake", "build", "Results")
    lib = root / ".lake/build/lib/lean"
    modules = sorted(".".join(p.relative_to(lib).with_suffix("").parts) for p in lib.rglob("*.olean"))
    if "Results" not in modules or "TurmiteLean.Highways.WordWalker" not in modules:
        raise ValueError("Incomplete local build")
    run(root, "lake", "env", "leanchecker", *modules)
    print(f"Kernel rechecked {len(modules)} local modules", flush=True)
    return lib


def check(miller, lib):
    # Miller's Lake environment supplies his dependencies. Add only the fresh local modules.
    env = dict(os.environ, LEAN_PATH=str(lib))
    report = run(miller, "lake", "env", "lean", "-R", str(HERE), "-o", str(lib / "MillerMirror.olean"),
                 str(HERE / "MillerMirror.lean"), env=env, capture=True)
    print(report.decode(), end="", flush=True)
    if report != (HERE / "axioms.txt").read_bytes():
        raise ValueError("Unexpected axiom report")
    names = re.findall(r"^#print axioms (\w+)$", (HERE / "MillerMirror.lean").read_text(), re.M)
    if not names or len(report.splitlines()) != len(names):
        raise ValueError("Missing axiom reports")
    for name, line in zip(names, report.decode().splitlines()):
        prefix = f"'TurmiteLean.Highways.MillerMirror.{name}' depends on axioms: ["
        if not line.startswith(prefix) or not line.endswith("]") or not set(line[len(prefix):-1].split(", ")) <= ALLOWED:
            raise ValueError(line)
    run(miller, "lake", "env", "leanchecker", "MillerMirror", env=env)
    print(f"Kernel rechecked MillerMirror with {len(names)} axiom reports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", type=Path, help="reuse an already replayed, clean pinned checkout")
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    os.environ.pop("LEAN_PATH", None)
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder).resolve()
        source = args.built.resolve() if args.built else work / "miller"
        upstream(source, args.built is not None)
        check(source, local(work / "local", source))
