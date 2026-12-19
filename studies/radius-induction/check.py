"""Rebuild the spatial criterion and the LRL proof in fresh scratch space."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--jobs", type=int, default=2, help="parallel checks of disjoint subtrees")
parser.add_argument("--keep", type=Path, help="retain the project in a new directory")
parser.add_argument("--quick", action="store_true", help="check general results and the smaller base only")
args = parser.parse_args()
if args.jobs < 1:
    parser.error("positive job count required")


def build(root):
    base = here.parent / "coverage"
    prior = here.parent / "short-powers"
    trips = here.parent / "return-excursions"
    shutil.copytree(base / "TurmiteLean", root / "TurmiteLean")
    shutil.copytree(prior / "Memory", root / "TurmiteLean/Highways/Memory")
    for src in (here / "lean-toolchain", prior / "Power.lean", prior / "Mirrors.lean",
                *trips.glob("*.lean"), *here.glob("*.lean")):
        shutil.copyfile(src, root / src.name)
    (root / "lakefile.toml").write_text((base / "lakefile.toml").read_text() + """
[[lean_lib]]
name = "RadiusProofs"
roots = ["Power","Mirrors","Fork","Return","Wide","Results","Radius","Barrier","Search","Induction","Split","Parity","Gate","Moving","Cut","Supply","Renew","Budget","Prefix","Ceiling","Lifetime","ShortLife"]
""")
    def run(*cmd, **opts):
        return subprocess.run(cmd, cwd=root, check=True, **opts)
    run("lake", "build", "Induction", "Split", "Moving", "Cut", "Supply", "Prefix", "Ceiling", "Lifetime", "ShortLife", env={**os.environ, "LEAN_NUM_THREADS":str(args.jobs)})
    audit = run("lake", "env", "lean", "Audit.lean", stdout=subprocess.PIPE)
    if audit.stdout != (here / "cut-axioms.txt").read_bytes():
        raise ValueError("unexpected moving square or charge axiom report")
    print("Checked", len(audit.stdout.splitlines()), "moving square and parity declarations")
    supply = run("lake", "env", "lean", "SupplyAudit.lean", stdout=subprocess.PIPE)
    if supply.stdout != (here / "supply-axioms.txt").read_bytes():
        raise ValueError("unexpected supply axiom report")
    print("Checked", len(supply.stdout.splitlines()), "entrance and reuse declarations")
    renewal = run("lake", "env", "lean", "RenewalAudit.lean", stdout=subprocess.PIPE)
    if renewal.stdout != (here / "renewal-axioms.txt").read_bytes():
        raise ValueError("unexpected renewal axiom report")
    print("Checked", len(renewal.stdout.splitlines()), "renewal declarations")
    ceiling = run("lake", "env", "lean", "CeilingAudit.lean", stdout=subprocess.PIPE)
    if ceiling.stdout != (here / "ceiling-axioms.txt").read_bytes():
        raise ValueError("unexpected upper bound axiom report")
    print("Checked", len(ceiling.stdout.splitlines()), "upper bound declarations")
    life = run("lake", "env", "lean", "LifetimeAudit.lean", stdout=subprocess.PIPE)
    if life.stdout != (here / "lifetime-axioms.txt").read_bytes():
        raise ValueError("unexpected lifetime axiom report")
    print("Checked", len(life.stdout.splitlines()), "lifetime declarations")
    brief = run("lake", "env", "lean", "ShortLifeAudit.lean", stdout=subprocess.PIPE)
    if brief.stdout != (here / "shortlife-axioms.txt").read_bytes():
        raise ValueError("unexpected short lifetime axiom report")
    print("Checked", len(brief.stdout.splitlines()), "short lifetime declarations")
    if args.quick:
        (root / "Quick.lean").write_text("""import Split
import Induction
namespace TurmiteLean.Highways.Radius
open Short
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
theorem LRL_base : Barrier LRL 2 := checked (fuel:=50) (by decide +kernel)
#print axioms induction_criterion
#print axioms LRL_base
end TurmiteLean.Highways.Radius
""")
        run("lake", "env", "lean", "-s131072", "Quick.lean")
        return
    run(sys.executable, "-B", here / "split.py")
    def verify(module):
        run("lake", "env", "lean", "-j1", "-s131072", "-o",
            ".lake/build/lib/lean/"+module+".olean", module+".lean")
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(verify, sorted(p.stem for p in root.glob("Part*.lean"))))
    verify("Three")
    result = run("lake", "env", "lean", "-j1", "-s131072", "Applications.lean", stdout=subprocess.PIPE)
    if result.stdout != (here / "axioms.txt").read_bytes():
        raise ValueError("unexpected axiom report")
    print("Checked", len(result.stdout.splitlines()), "declarations including the radius-three search")


if args.keep:
    args.keep.mkdir()
    build(args.keep.resolve())
else:
    with tempfile.TemporaryDirectory() as temp:
        build(Path(temp))
