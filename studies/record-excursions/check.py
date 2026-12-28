"""Build and replay the self-contained literal LLRRL record interval proof."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent

def require(test, description):
    if not test:
        raise SystemExit(description)

def run(*args):
    p = subprocess.run(args, cwd=work, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(p.stdout)
    return p.stdout

env = dict(os.environ, LEAN_NUM_THREADS="1")
for name in ("LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN"):
    env.pop(name, None)

files = sorted((here / "src").iterdir()) + [here / "axioms.txt", here / "check.py"]
manifest = "".join(hashlib.sha256(f.read_bytes()).hexdigest() + "  " +
                   f.relative_to(here).as_posix() + "\n" for f in files)
require(manifest == (here / "SHA256SUMS").read_text(), "Study source hashes differ")
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp) / "proof"
    shutil.copytree(here / "src", work)
    modules = sorted(f.stem for f in work.glob("*.lean"))
    require(len(modules) == 27, "Unexpected set of Lean modules")
    version = run("lean", "--version").strip()
    require(version.startswith("Lean (version 4.37.0,"), version)
    print(version, flush=True)
    build = run("lake", "build", "LiteralCuts")
    require(not re.search(r"warning:|error:|sorryAx|Lean.ofReduceBool", build), build)
    actual = sorted(re.findall(r"^info: \S+ ('.*?'.*depend.*axioms.*)$", build, re.M))
    expected = (here / "axioms.txt").read_text().splitlines()
    require(len(actual) == 70 and actual == expected, "Unexpected axiom reports\n" + build)
    for report in actual:
        if report.endswith("does not depend on any axioms"):
            continue
        names = report.split("depends on axioms: [", 1)[1].removesuffix("]").split(", ")
        require(set(names) <= {"propext", "Classical.choice", "Quot.sound"}, report)
    print("Matched all 70 axiom reports.", flush=True)
    replay = run("lake", "env", "leanchecker", "--verbose", *modules)
    require(sorted(replay.splitlines()) == ["replaying " + m for m in modules], replay)
    print(replay, end="")
    print("Kernel replay passed for all 27 modules.")
