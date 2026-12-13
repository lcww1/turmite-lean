"""Write Lean source for ONE finite row, without trusting its numerical claims.

No builds run here. Use a fresh output directory for the generated module.
For long transients, measure disk and CPU cost on a short segment first.
"""
import argparse
import csv
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BASE = "TurmiteLean.Highways.SingleRight"
LEAN = ROOT / "TurmiteLean/Highways/SingleRight"


def data(n):
    with (ROOT / "docs/single_right_blank_data/entrances.csv").open() as f:
        row = next(r for r in csv.DictReader(f) if int(r["n"]) == n)
    text = (LEAN / "Ledger.lean").read_text()
    pattern = rf"⟨{n},{row['step']},⟨[^\n]+?\),?⟩"
    # The frame has a direction after its coordinates. The final pair is the drift.
    entry = re.search(pattern, text)
    if not entry or not entry.group().endswith(f"({row['dx']},{row['dy']})⟩"):
        raise ValueError("Missing or malformed ledger entry")
    return row, entry.group()


def positive(value):
    i = int(value)
    if i <= 0:
        raise argparse.ArgumentTypeError("Expected a positive integer")
    return i


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int)
    p.add_argument("out", type=Path)
    p.add_argument("--offset", type=positive, default=4096,
                   help="First square's column. Reduce to shorten packed rows.")
    p.add_argument("--span", type=positive, default=8200,
                   help="Upper local x in the strip. Lean checks the bound.")
    p.add_argument("--chunk", type=positive, default=2048)
    p.add_argument("--parts", type=positive, default=1)
    a = p.parse_args()
    if not 7 <= a.n < 690:
        p.error("The finite table covers 7 through 689.")
    n = a.n
    r, digits = data(n)
    count = int(r["completed_rights"])
    if a.parts > count:
        p.error("More parts than right turns.")
    a.out.mkdir(exist_ok=False, parents=True)
    name = f"Case{n}"
    imports = []
    joined = ""
    for j in range(a.parts):
        start = count * j // a.parts
        size = count * (j+1) // a.parts - start
        label = f"computed{n}part{j}"
        part = f"{name}Part{j}"
        imports.append(f"import {part}")
        (a.out / f"{part}.lean").write_text(
            f"import {BASE}.KernelChunks\n\n"
            "set_option maxHeartbeats 0\nset_option maxRecDepth 200000\n\n"
            f"#blank_from {label} {n-2} {a.offset} {start} {a.chunk} {size}\n")
        joined = f"(chain {joined} {label})" if j else label
    (a.out / f"{name}.lean").write_text(
        f"import {BASE}.Observe\n" + "\n".join(imports) + f"""

namespace {BASE}.Generated{n}

open KernelMachine

def reading : Compression.Reading :=
  {digits}

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem measured : reading.Recorded := by
  have cert := {joined}
  exact confirm reading {a.offset} {a.span} {count} (by decide)
    cert (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word {n-2}) ({r['step']}+i)) {r['period']} ({r['dx']},{r['dy']}) :=
  (reading.sound (by decide +kernel) measured).2

#print axioms least

end {BASE}.Generated{n}
""")
    print(f"Wrote {a.parts} parts and {name}.lean for {count:,} right turns.")
    print("The files are proof proposals. Compile every part and the final module to check them.")


if __name__ == "__main__":
    main()
