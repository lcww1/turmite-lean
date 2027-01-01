"""Regenerate both literal theorem families and check them against Homing Ants."""
import argparse
import csv
from fractions import Fraction
from io import StringIO
from itertools import product
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from decay import prices

PIN = "676973e9749ace20fe60731800acd8915ff425cd"
MODULES = ["AtlasBridge", "AtlasCases", "AtlasWalker", "AtlasLiteral"]


def enumerate_words():
    for n in range(2, 17):
        for suffix in product("RL", repeat=n-1):
            w = "R" + "".join(suffix)
            fees = prices(w)
            if fees and fees[1] < 1:
                a = w.translate(str.maketrans("LR", "RL"))
                yield a, w, str(fees[1]), "AtlasBridge.atlas_" + a


def letters(s):
    return "(word [" + ",".join("." + x for x in s) + "])"


def generate():
    rows = sorted(enumerate_words(), key=lambda r: (len(r[0]), r[0]))
    assert len(rows) == len({r[0] for r in rows}) == 360
    table = StringIO()
    writer = csv.writer(table, lineterminator="\n")
    writer.writerow(["word", "mirror", "theta", "theorem"])
    writer.writerows(rows)
    cases = ["import AtlasBridge\nopen WordAnt\nnamespace AtlasBridge\nset_option maxHeartbeats 2000000"]
    literal = ["""import AtlasWalker
import AtlasCases
open TurmiteLean TurmiteLean.Highways
namespace AtlasBridge
set_option maxHeartbeats 2000000"""]
    for a, w, q, declaration in rows:
        assert 0 < Fraction(q) < 1
        cases.append(f"""
theorem exclude_{a} : Excluded {letters(a)} := by
  apply certify _ {letters(w)} (q := {q})
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨{w.index('L')}, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_{a}""")
        turns = ",".join(".left" if x == "L" else ".right" for x in a)
        literal.append(f"""
theorem atlas_{a} :
    ¬ TranslatedTail (fun t => (orbit ⟨[{turns}], by decide⟩ t).cell) :=
  transfer _ exclude_{a}
#print axioms {declaration}""")
    files = {"theorems.csv": table.getvalue()}
    for name, lines in [("AtlasCases", cases), ("AtlasLiteral", literal)]:
        files[name + ".lean"] = "\n".join(lines) + "\nend AtlasBridge\n"
    return files, rows


def run(*args, **kwargs):
    try:
        return subprocess.run(args, check=True, **kwargs)
    except subprocess.CalledProcessError as err:
        if err.stdout:
            print(err.stdout)
        raise


def verify(homing, rows):
    # Prepend the fresh output directory to Lake's search path. Never import
    # Walker or bridge objects from an earlier build.
    os.chdir(homing)
    assert run("git", "rev-parse", "HEAD", capture_output=True, text=True).stdout.strip() == PIN
    run("git", "diff", "--quiet", "HEAD", "--")
    run("shasum", "-a", "256", "-c", "SHA256SUMS", stdout=subprocess.DEVNULL)
    run("lake", "build", "Solution", "Examples")
    with TemporaryDirectory() as tmp:
        out = Path(tmp).resolve()
        path = run("lake", "env", "printenv", "LEAN_PATH", capture_output=True, text=True).stdout.strip()
        env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + path)
        prefix = Path(run("lean", "--print-prefix", capture_output=True, text=True).stdout.strip())
        done = set()

        def compile_one(name, root):
            rel = Path(name.replace(".", "/"))
            source = root / rel.with_suffix(".lean")
            for dep in re.findall(r"^import (TurmiteLean[.\w]+)", source.read_text(), re.M):
                if dep not in done:
                    compile_one(dep, ROOT)
            obj = out / rel.with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            print("Checking", name, flush=True)
            result = run(str(prefix / "bin/lean"), "-s65536", "-R", str(root), "-o", str(obj),
                         str(source), env=env, stdout=subprocess.PIPE, text=True)
            done.add(name)
            return result.stdout

        reports = ""
        for module in MODULES:
            reports += compile_one(module, HERE)
        expected = ["noTranslation", "certify", *("exclude_" + r[0] for r in rows),
                    "mappedRun", "transfer", *("atlas_" + r[0] for r in rows)]
        canonical = "".join(f"'AtlasBridge.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                            for name in expected)
        if reports != canonical or reports != (HERE / "axioms.txt").read_text():
            raise ValueError("Unexpected Lean output or axiom report.\n" + reports[:2000])
        run(str(prefix / "bin/leanchecker"), "-v", *MODULES, env=env)
        print("Kernel replay passed for all four modules and 724 axiom reports.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("homing", nargs="?", type=Path, help="checkout of josh150/homing-ants at " + PIN)
    parser.add_argument("--generate", action="store_true", help="write CSV and literal theorem sources")
    args = parser.parse_args()
    files, rows = generate()
    for name, content in files.items():
        if args.generate:
            (HERE / name).write_text(content)
        assert (HERE / name).read_bytes() == content.encode(), name
    for name in MODULES:
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b",
                             (HERE / (name + ".lean")).read_text())
    print("360 spellings, fractions and both theorem families match the enumeration.", flush=True)
    if args.homing:
        verify(args.homing.resolve(), rows)
