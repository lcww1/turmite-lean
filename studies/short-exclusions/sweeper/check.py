"""Build McNamara's pinned sweeper in scratch, then check the mirror and windows."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
PIN = "9f933d66bcbdf405a81095a7c95a655773cf95b4"
TREE = "experiments/archive/2026-10-rlrlll-macro-transition/lean"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--fork", type=Path, help="local checkout containing the preserved upstream commit")
parser.add_argument("--windows", type=Path, help="compare with the Field Atlas exclusions directory")
args = parser.parse_args()
os.environ.setdefault("LEAN_NUM_THREADS", "2")
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    repo = args.fork
    for line in (HERE / "sweeper.sha256").read_text().splitlines():
        digest, name = line.split()
        if repo is None:
            with urlopen(f"https://raw.githubusercontent.com/lcww1/turmite-autoresearch/{PIN}/{TREE}/{name}", timeout=90) as source:
                raw = source.read()
        else:
            raw = subprocess.check_output(["git", "-C", repo, "show", f"{PIN}:{TREE}/{name}"])
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(name)
        (root / name).write_bytes(raw)
    for name in ("Windows.lean", "Exclusion.lean"):
        shutil.copyfile(HERE / name, root / name)
    subprocess.run(["lake", "build", "PlaneForever"], cwd=root, check=True)
    for name, receipt in (("Windows.lean", "windows.txt"), ("Exclusion.lean", "axioms.txt")):
        output = subprocess.check_output(["lake", "env", "lean", name], cwd=root)
        print(output.decode(), end="")
        if output != (HERE / receipt).read_bytes():
            raise ValueError(receipt)
    for file in ("q1-n1.txt", "q2-n107.txt"):
        content = (root / file).read_bytes()
        print(hashlib.sha256(content).hexdigest(), file)
        if args.windows and (args.windows / file).read_bytes() != content:
            raise ValueError(file)
