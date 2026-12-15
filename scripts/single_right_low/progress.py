#!/usr/bin/env python3
"""Write and check a combined reduction for explicitly chosen, completed lengths.

The initial five calibrations are always included. For each extra n the
script requires an existing checked module, then imports it into a new
theorem. Lake and the Lean kernel are the authority for every claim.
"""
import argparse
import csv
import io
import textwrap
from pathlib import Path
import subprocess
from replay import BASE, PREFIX, HERE, ROOT, create, load


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("extra", nargs="+", type=int)
    args = parser.parse_args()
    if ROOT != Path.cwd().resolve():
        parser.error("Run at the repository root")
    queue = load(HERE / "queue.csv")
    pilot = [n for n, r in queue.items() if r["calibration"] == "yes"]
    if len(set(args.extra)) != len(args.extra) or any(n not in queue or n in pilot for n in args.extra):
        parser.error("Lengths must be distinct non-pilot entries from queue.csv")
    lib = Path(".lake/build/lib/lean") / BASE
    missing = [str(n) for n in [*pilot, *args.extra] if not (lib / f"Checked{n}.olean").is_file()]
    if missing:
        parser.error("Build the individual checked modules first for " + ", ".join(missing))
    selected = [n for n in queue if n in args.extra]
    count = len(selected)
    serial = "_".join(map(str, selected))
    ids = ",".join(map(str, selected))
    branches = " | ".join(["rfl"]*count)
    cases = "\n".join(f"  · exact ⟨_,_,Checked{n}.least⟩" for n in selected)
    imports = "\n".join(f"import {PREFIX}.Checked{n}" for n in selected)
    before = load(Path("docs/single_right_finite_data/outstanding.csv"))
    remaining = [n for n in before if n not in pilot and n not in selected]
    if len(before) != 608 or len(remaining) != 603-count:
        raise ValueError("The historical index differs from the fixed starting revision")
    literal = ", ".join(map(str, remaining))
    literal = "\n      ".join(textwrap.wrap(literal, width=90))
    module = "LowAfter" + serial
    target = f"{PREFIX}.Blank.Finite.Low.After{serial}"
    create(BASE / f"{module}.lean", f"""import {PREFIX}.LowPilot
{imports}

/-! A further finite reduction composed with the five calibration cases. -/
namespace {target}

open Compression

def additional : List Nat := [{ids}]
def pending := exclude pendingPilot additional

theorem proved (n : Nat) (h : n ∈ additional) : HasPeriod (n-2) (56*n-52) := by
  simp only [additional,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with {branches}
{cases}

theorem reduced :
    (∀ n ∈ outstanding, HasPeriod (n-2) (56*n-52)) ↔
    (∀ n ∈ pending, HasPeriod (n-2) (56*n-52)) :=
  pilot_iff.trans (remove_iff proved)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem count :
    pending.length = {603-count} ∧ (pending.filter (· < 65)).length = {46-count} := by
  unfold pending pendingPilot exclude outstanding remaining
  rw [(lengths Ledger.checked).1]
  decide +kernel

/-- Exact first column of the revised outstanding table. -/
theorem matches_list :
    pending =
      [{literal}] := by
  unfold pending pendingPilot exclude outstanding remaining
  rw [(lengths Ledger.checked).1]
  decide +kernel

theorem no_duplicates : pending.Nodup := by
  unfold pending exclude
  exact pendingPilot_nodup.filter _

end {target}
""")
    subprocess.run(["lake", "build", f"{PREFIX}.{module}"], check=True)
    data = Path("docs/single_right_low_data") / serial
    data.mkdir(exist_ok=True, parents=True)
    tables = {
        "outstanding": remaining,
        "below65": [n for n in queue if n in remaining],
        "newly_checked": [*pilot, *selected],
    }
    for label, indexes in tables.items():
        text = io.StringIO()
        writer = csv.DictWriter(text, fieldnames=list(before[7]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(before[n] for n in indexes)
        create(data / (label + ".csv"), text.getvalue())
    print(f"Reduced by {5+count} lengths, leaving {46-count} below 65 and {603-count} overall.")


if __name__ == "__main__":
    main()
