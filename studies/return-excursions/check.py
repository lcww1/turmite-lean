"""Build the return criteria against the archived physical walker in a fresh project."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
base = here.parent / "coverage"
powers = here.parent / "short-powers"
os.environ.setdefault("LEAN_NUM_THREADS", "2")
with tempfile.TemporaryDirectory() as folder:
    root = Path(folder)
    shutil.copytree(base / "TurmiteLean", root / "TurmiteLean")
    shutil.copytree(powers / "Memory", root / "TurmiteLean/Highways/Memory")
    for src in (here / "lean-toolchain", powers / "Power.lean", powers / "Mirrors.lean", *here.glob("*.lean")):
        shutil.copyfile(src, root / src.name)
    (root / "lakefile.toml").write_text((base / "lakefile.toml").read_text() + """
[[lean_lib]]
name = "Excursions"
roots = ["Power", "Mirrors", "Fork", "Return", "Wide", "Results"]
""")
    subprocess.run(["lake", "build", "Results"], cwd=root, check=True)
    report = subprocess.check_output(["lake", "env", "lean", "Results.lean"], cwd=root)
    if report != (here / "axioms.txt").read_bytes():
        raise ValueError("Axiom report differs")
    print("Checked all", len(report.splitlines()), "declarations")
