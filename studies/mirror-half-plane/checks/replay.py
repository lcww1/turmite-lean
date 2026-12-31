"""Build, inspect all named results and replay the new modules. Python 3.9+."""
import hashlib, os, re, subprocess, sys
from pathlib import Path

root=Path(__file__).resolve().parent
os.chdir(root)
os.environ.setdefault("LEAN_NUM_THREADS","2")

def require(h,why):
    if not h: raise RuntimeError(why)
def run(*cmd):
    print("Running",Path(cmd[0]).name,*cmd[1:],flush=True)
    p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if p.returncode:
        print(p.stdout[-3000:])
        raise RuntimeError(f"Exit status {p.returncode}")
    return p.stdout

def inspect():
    for line in Path("INPUTS.sha256").read_text().splitlines():
        sha,path=line.split("  ",1)
        require(hashlib.sha256(Path(path).read_bytes()).hexdigest()==sha,path)
    require("version 4.34.1," in run("lean","--version"),"wrong Lean version")
    folders=("Companion","MirrorProbability","GridComparison")
    expected={p for folder in folders for p in [Path(folder+".lean"),*Path(folder).glob("*.lean")]}
    for p in sorted(expected):
        require(not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|ofReduceNat|trustCompiler|unsafe|extern|implemented_by|run_cmd)\b",p.read_text()),p)
    out=run("lake","build")
    require("warning:" not in out and "error:" not in out,out[-500:])
    lib=Path(".lake/build/lib/lean")
    require(all((lib/p.with_suffix(".olean")).is_file() for p in expected),"missing module")
    main=run("lake","env","lean","checks/Standalone.lean")
    require(main==Path("evidence/standalone.log").read_text() and
            "Standalone recurrence checked. No grid comparison imported." in main, "standalone recurrence")
    print("Checked recurrence and arbitrarily late returns without the grid comparison.")
    def comparison_names(source):
        return re.findall(r"`(TurmiteLean[.]Redraw[.]Probability[.](?:Square[.])?[a-zA-Z_]+)",Path(source).read_text())
    targets=comparison_names("checks/Standalone.lean")
    require(len(set(targets))==3 and targets==comparison_names("checks/Entries.lean"),"comparison controls")
    entries=run("lake","env","lean","checks/Entries.lean")
    require(entries==Path("evidence/entries.txt").read_text(),"unexpected declaration list")
    print("Confirmed the three comparison declarations with GridComparison imported.")
    names=[line.split()[1] for line in entries.splitlines()]
    require(len(names)==len(set(names)) and len(names)==422,"incomplete declaration list")
    require(Path("checks/Audit.lean").read_text()=="import MirrorProbability\nimport Companion\nimport GridComparison\n"+"".join("#print axioms "+n+"\n" for n in names),"audit list")
    audit=run("lake","env","lean","checks/Audit.lean")
    require(audit==Path("evidence/axioms.txt").read_text(),"unexpected axiom list")
    lines=audit.replace(",\n ",", ").splitlines()
    require(len(lines)==len(names),"incomplete axiom report")
    for name,line in zip(names,lines):
        if line==repr(name)+" does not depend on any axioms": continue
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",line)
        require(m and m[1]==name and set(m[2].split(", "))<={"propext","Classical.choice","Quot.sound"},line)
    print(f"Checked {len(names)} named declarations")
    os.environ["LEAN_NUM_THREADS"]="1"
    logs=run("lake","env","leanchecker","-v",*folders)
    mods={p.with_suffix("").as_posix().replace("/",".") for p in expected}
    replayed={l[10:] for l in logs.splitlines() if l.startswith("replaying ")}
    require(mods==replayed,(mods-replayed,replayed-mods))
    print(f"Replayed {len(mods)} modules against their imports.")
    if "--proofs-only" not in sys.argv:
        require(__debug__ and not os.environ.get("PYTHONOPTIMIZE"),"Use Python with assertions enabled")
        for name in ("coverage","large"):
            require(run(sys.executable,"-B",f"checks/{name}.py")==Path(f"checks/{name}.json").read_text(),name)
        print("All direct walks, decodings and holdouts matched.")

if __name__=="__main__":
    inspect()
