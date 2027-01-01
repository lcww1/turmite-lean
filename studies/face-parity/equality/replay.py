"""Usage: python3 -B replay.py PATH_TO_HOMING_ANTS"""
import os, sys, re, subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
root = here.parents[2]
homing = Path(sys.argv[1]).resolve()
atlas = root / "studies/face-parity/atlas"
modules = ["AtlasBridge", "AtlasWalker", "Boundary", "Account", "Growth", "BoundaryCases"]
def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)
def capture(*args):
    return subprocess.check_output(args, text=True).strip()

if capture("git", "-C", homing, "rev-parse", "HEAD") != "676973e9749ace20fe60731800acd8915ff425cd":
    raise ValueError("Wrong Homing Ants revision")
run("git", "-C", homing, "diff", "--quiet", "HEAD", "--")
os.chdir(homing)
run("shasum","-a","256","-c","SHA256SUMS",stdout=subprocess.DEVNULL)
run("lake","build","Solution","Examples")
with TemporaryDirectory() as tmp:
    out = Path(tmp).resolve()
    env = dict(os.environ, LEAN_PATH=str(out)+os.pathsep+capture("lake","env","printenv","LEAN_PATH"))
    prefix = Path(capture("lean","--print-prefix")) / "bin"
    done = set()
    def compile_one(name, src):
        rel = Path(name.replace(".", "/"))
        source = src / rel.with_suffix(".lean")
        for dep in re.findall(r"^import (TurmiteLean[.\w]+)", source.read_text(), re.M):
            if dep not in done:
                compile_one(dep, root)
        obj = out / rel.with_suffix(".olean")
        obj.parent.mkdir(parents=True,exist_ok=True)
        print("Checking",name,flush=True)
        result = subprocess.run([prefix/"lean","-s65536","-R",src,"-o",obj,source],
                                env=env,stdout=subprocess.PIPE,text=True)
        if result.returncode:
            print(result.stdout)
            result.check_returncode()
        done.add(name)
        return result.stdout
    reports = "".join(compile_one(m,atlas if m.startswith("Atlas") else here) for m in modules)
    if reports != (here/"axioms.txt").read_text():
        raise ValueError("Unexpected axiom list or compiler output.\n"+reports[:1500])
    run(prefix/"leanchecker","-v",*modules,env=env)
    print("Replayed",len(modules),"modules and matched",len(reports.splitlines()),"axiom reports.")
