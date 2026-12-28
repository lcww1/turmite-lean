"""Rebuild the logical implication. Pass --full to repeat the compiled calculation."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent
ARG = "4886402482"
EXPECTED = "Direct.test " + ARG + " = true\n"


def run(*args, capture=False):
    return subprocess.run(args, cwd=ROOT, check=True, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def check(full):
    os.environ.pop("LEAN_PATH", None)
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    reports = ROOT / "run-verified"
    recorded = (reports / "program.sha256").read_text().splitlines()
    # The recorded binary hash identifies the historical build only.
    for name in ["Direct.lean", "Blank.lean"]:
        if sha256((ROOT / name).read_bytes()).hexdigest() + "  " + name not in recorded:
            raise ValueError("Program source changed: " + name)
    names = {p.relative_to(ROOT) for p in ROOT.rglob("*.lean")
             if ".lake" not in p.parts and p.relative_to(ROOT) not in {Path("Conclusions.lean"), Path("Audit.lean")}}
    digests = "".join(sha256((ROOT / f).read_bytes()).hexdigest() + "  " + str(f) + "\n"
                      for f in sorted(names))
    if len(names) != 83 or digests != (reports / "sources.sha256").read_text():
        raise ValueError("Original Lean source set or content changed")
    if (reports / "computed.txt").read_text() != EXPECTED:
        raise ValueError("Unexpected historical output")
    version = run("lean", "--version", capture=True)
    if not version.startswith("Lean (version 4.34.1,"):
        raise ValueError(version)
    print(version.strip(), flush=True)
    run("lake", "build")
    audit = run("lake", "env", "lean", "Audit.lean", capture=True)
    if audit != (ROOT / "axioms.txt").read_text():
        raise ValueError("Different axiom report")
    rows = re.sub(r",\n +", ", ", audit).splitlines()
    if len(rows) != 13:
        raise ValueError("Missing audit entries")
    for line in rows:
        if line.endswith(" does not depend on any axioms"):
            continue
        match = re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]+)\]", line)
        if not match or set(match[1].split(", ")) - {"Classical.choice", "propext", "Quot.sound"}:
            raise ValueError(line)
    lib = ROOT / ".lake/build/lib/lean"
    modules = sorted(".".join(p.relative_to(lib).with_suffix("").parts) for p in lib.rglob("*.olean"))
    required = {"Sound","Conclusions","Blank","Direct","Frontier","Times","Laws","EdgeStudy"}
    if not required <= set(modules):
        raise ValueError("Incomplete build")
    print(f"Matched {len(rows)} axiom reports. Replaying {len(modules)} modules.", flush=True)
    run("lake", "env", "leanchecker", *modules)
    print("Kernel replay passed for the implication. The Boolean remains an input.", flush=True)
    if full:
        result = run(".lake/build/bin/blank", ARG, capture=True)
        if result != EXPECTED:
            raise ValueError(result)
        print("Fresh compiled run:", result.strip())
    else:
        print("Historical compiled result only. Use --full to rerun all 99,999,040,109 moves.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="run the large executable from blank")
    check(parser.parse_args().full)
