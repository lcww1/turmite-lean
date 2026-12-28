"""Verify the public single-right package. No access to the original runs needed."""
import argparse
import csv
import hashlib
from pathlib import Path
import subprocess as sp

from generate import PACKAGE, STEP, must, sources

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NS = Path(*PACKAGE.split("."))
LENGTHS = [20, 24, 26, 31, 43, 51, 52]
TOOLCHAIN = "leanprover/lean4:v4.34.1"


def table(name):
    with (HERE / name).open() as file:
        return list(csv.DictReader(file))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def generate():
    must((ROOT / "lean-toolchain").read_text().strip() == TOOLCHAIN, "Lean version")
    ledger = (ROOT / NS / "Ledger.lean").read_text()
    cases = table("cases.csv")
    must([int(c["n"]) for c in cases] == LENGTHS, "case list")
    modules = table("modules.csv")
    grids = table("grids.csv")
    result = {}
    for c in cases:
        r = {key: int(value) for key, value in c.items() if key != "tape_sha256"}
        n = r["n"]
        must(r["period"] == 56*n - 52, "period")
        must(r["segments"] == (r["rights"] + STEP - 1) // STEP, "segment count")
        rows = [m for m in modules if m["n"] == str(n)]
        reading, = [line.strip().rstrip(",]") for line in ledger.splitlines()
                    if line.strip().startswith(f"⟨{n},")]
        direction = ("north", "east", "south", "west")[r["heading"]]
        must(reading.startswith(f"⟨{n},{r['step']},⟨({r['x']},{r['y']}),.")
             and reading.split("⟩,", 1)[1].startswith(f".{direction},")
             and reading.endswith(f",{r['period']},({r['dx']},{r['dy']})⟩"), f"ledger row {n}")
        parts = list(sources(r, r, ledger))
        must(len(rows) == len(parts), f"module count for {n}")
        for (phase, short, text, _, _), entry in zip(parts, rows):
            module = PACKAGE + "." + short
            must((entry["module"], entry["phase"]) == (module, phase), module)
            must(digest(text.encode()) == entry["source_sha256"], module)
            if phase == "entrance":
                must("  " + reading in text.splitlines(), f"reading for {n}")
            if phase in ("entrance", "join", "case"):
                path = HERE / "proofs" / Path(*short.split(".")).with_suffix(".lean")
                must(path.read_bytes() == text.encode(), str(path))
        proposals = [p for p in grids if p["n"] == str(n)]
        must([int(p["index"]) for p in proposals] == list(range(1, r["segments"])), "grids")
        result[n] = (r, parts, proposals, c["tape_sha256"])
    must(sum(len(v[1]) for v in result.values()) == len(modules) == 1155, "modules")
    must(sum(len(v[2]) for v in result.values()) == len(grids) == 997, "proposals")
    print("All 1,155 Lean sources match, including the 21 displayed files.", flush=True)
    return result


def compiler(work, name, source):
    binary = work / name
    sp.run(["c++", "-O3", "-std=c++17", source, "-o", binary], check=True)
    return binary


def check_literal(binary, r, expected):
    word = "L" * (r["n"] - 2) + "RL"
    args = [word] + [str(r[k]) for k in ("step", "period", "dx", "dy")]
    data = sp.check_output([binary, *args])
    must(digest(data) == expected, f"literal replay of {word}")
    header, _, turns, reads, headings = data.decode().splitlines()
    must(header.split()[:5] == args, "tape parameters")
    must(header.split()[6:9] == [str(r[k]) for k in ("x", "y", "heading")], "entry")
    must(len(headings) == len(turns) == r["period"] and turns.count("R") == 42, "tape")
    must("".join(word[int(i)] for i in reads.split()) == turns, "reads")


def check_grids(work, binary, r, proposals):
    out = work / ".lake/finite-input" / str(r["n"])
    out.mkdir(parents=True)
    args = [str(r[k]) for k in ("n", "offset", "width", "rights")]
    answer = sp.check_output([binary, out, *args, str(STEP)], text=True)
    must([int(x) for x in answer.split()[:4]] == [r[k] for k in ("step", "x", "y", "heading")],
         "compressed endpoint")
    must(len(list(out.iterdir())) == len(proposals), "grid count")
    for p in proposals:
        file = out / (p["index"] + ".txt")
        must(digest(file.read_bytes()) == p["sha256"], str(file))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, help="new scratch directory")
    parser.add_argument("--literal", action="store_true", help="replay individual moves")
    parser.add_argument("--grids", action="store_true", help="recreate proposal inputs")
    parser.add_argument("--case", type=int, choices=LENGTHS, help="restrict costly stages")
    args = parser.parse_args()
    data = generate()
    if not (args.literal or args.grids):
        return
    if not args.work:
        parser.error("supply --work with a new directory")
    work = args.work.resolve()
    work.mkdir()
    if args.literal:
        literal = compiler(work, "literal", HERE / "literal.cpp")
    if args.grids:
        finite = compiler(work, "finite", ROOT / "scripts/single_right_classification/finite.cpp")
    for n, (r, parts, proposals, tape) in data.items():
        if args.case and n != args.case:
            continue
        if args.grids:
            check_grids(work, finite, r, proposals)
            print(f"{n} passed {len(proposals)} grid checks", flush=True)
        if args.literal:
            check_literal(literal, r, tape)
            print(f"{n} matched the full literal tape", flush=True)


if __name__ == "__main__":
    main()
