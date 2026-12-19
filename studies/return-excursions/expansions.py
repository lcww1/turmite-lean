"""Build the optional blank-start applications, including their original entrance proofs."""
import argparse
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("which", choices=("squares","west"))
parser.add_argument("--keep", type=Path, help="use a new scratch directory and keep the build")
parser.add_argument("--jobs", type=int, default=2)
args = parser.parse_args()
if args.jobs<1:
    parser.error("positive job count required")
os.environ["LEAN_NUM_THREADS"]=str(args.jobs)


def build(root):
    def run(*cmd,**kwargs):
        return subprocess.run(cmd,cwd=root,check=True,**kwargs)
    base=here.parent/"coverage"
    orig=here.parent/"short-exclusions"/args.which
    shared=here.parent/"short-powers"
    shutil.copytree(base/"TurmiteLean",root/"TurmiteLean")
    shutil.copytree(shared/"Memory",root/"TurmiteLean/Highways/Memory")
    for name in ("Power","Mirrors"):
        shutil.copyfile(shared/(name+".lean"),root/(name+".lean"))
    for name in ("Fork","Return","Wide","Results"):
        shutil.copyfile(here/(name+".lean"),root/(name+".lean"))
    shutil.copyfile(here/"lean-toolchain",root/"lean-toolchain")
    target="SquareReads" if args.which=="squares" else "WestReads"
    shutil.copyfile(here/"applications"/(target+".lean"),root/(target+".lean"))
    lake=(base/"lakefile.toml").read_text()
    modules=["Power","Mirrors","Fork","Return","Wide","Results"]
    for p in sorted(orig.glob("*.lean")):
        if p.stem=="Results":
            continue
        if p.stem=="West":
            shutil.copyfile(p,root/"TurmiteLean/Highways/GrowingStrips/West.lean")
        else:
            shutil.copyfile(p,root/p.name)
            if p.stem not in ("Bridge","Verified","Conclusion"):
                modules.append(p.stem)
    import json
    (root/"lakefile.toml").write_text(lake+'\n[[lean_lib]]\nname="Excursions"\nroots='+json.dumps(modules)+'\n')
    run("lake","build","Excursions")
    if args.which=="west":
        def check(module):
            run("lake","env","lean","-o",".lake/build/lib/lean/"+module+".olean",module+".lean")
        check("Verified")
        check("Bridge")
        run(os.environ.get("CXX","c++"),"-O3","-std=c++17",orig/"make_trace.cpp","-o",root/"trace")
        with (root/"state.log").open("w") as log:
            run(root/"trace","2048",stdout=log)
        run("lake","env",sys.executable,"-B",orig/"groups.py",str(args.jobs))
        check("Conclusion")
    result=run("lake","env","lean",target+".lean",stdout=subprocess.PIPE)
    print(result.stdout.decode(),end="")
    if result.stdout!=(here/"applications"/(target+".txt")).read_bytes():
        raise ValueError("axiom report differs")


if args.keep:
    args.keep.mkdir()
    build(args.keep.resolve())
else:
    with tempfile.TemporaryDirectory() as tmp:
        build(Path(tmp))
