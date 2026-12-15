#!/usr/bin/env python3
"""Prepare and build one previously open blank-start row.

The first five lengths reproduce the original scalar calibration. Later rows
use a chain of Lean modules with sparse named rows. Rerunning an interrupted
job asks Lake to validate existing outputs and resume from the first missing
or changed dependency. Run at the repository root. Keep the .lake directory.
"""
import argparse
import csv
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from control import wait

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
BASE = Path("TurmiteLean/Highways/SingleRight")
PREFIX = "TurmiteLean.Highways.SingleRight"
DATA = Path("docs/single_right_blank_data/entrances.csv")
STRIDE, CHUNK = 983040, 4096


def load(path):
    with path.open() as f:
        return {int(r["n"]): r for r in csv.DictReader(f)}


def create(path, body):
    if path.exists():
        if path.read_text() != body:
            raise ValueError(f"Refusing to overwrite a different source file at {path}")
    else:
        path.write_text(body)


def margins(n, count, logs, row):
    """The scout only proposes margins. Lean checks the column and future strip."""
    exe = logs / "scan"
    cpp = HERE.parent / "single_right_finite" / "scan.cpp"
    subprocess.run(["c++", "-O3", "-std=c++17", cpp, "-o", exe], check=True)
    out = subprocess.check_output([exe], input=f"{n} {count} {n} {count}\n", text=True)
    r = next(csv.DictReader(out.splitlines()))
    if (int(r["lo"]), int(r["common"]), int(r["clock_lo"]), int(r["x"]), int(r["y"]), int(r["h"])) != (
            n, count, int(row["step"]), int(row["x"]), int(row["y"]), int(row["heading"])):
        raise ValueError("Scout did not reach the requested ledger state")
    x, y, h, x0, x1, y0, y1 = (int(r[k]) for k in ("x", "y", "h", "xmin", "xmax", "ymin", "ymax"))
    off = 2-x0
    width = max(off+x1+4, 2*max(-y0, y1)+8)
    vertical = [y-y0, y-y0+6, y1-y, y1-y+6][h]
    horizontal = [x1-x+7, x+off+1, x+off+7, x1-x+1][h]
    return width, off, max(8, min(vertical, horizontal)+1), horizontal < vertical


def chain(n, count, off, span, horizontal, row):
    folder = f"Rolling{n}"
    parts = BASE / folder
    parts.mkdir(exist_ok=True)
    previous = "Fused.Delta"
    for i, start in enumerate(range(0, count, STRIDE)):
        length = min(STRIDE, count-start)
        label = f"srRoll{n}p{i}"
        command = (f"#chain_start {label} {n-2} {off}" if not i else
                   f"#chain_next {label} srRoll{n}p{i-1}")
        part = f"Part{i:04}"
        create(parts / f"{part}.lean", f"""import {PREFIX}.{previous}

/- From blank through {start+length} completed right turns, including the preceding modules. -/
set_option maxHeartbeats 0
set_option maxRecDepth 200000

{command} {CHUNK} {length}
""")
        previous = f"{folder}.{part}"
    module = "Horizontal" if horizontal else "Observe"
    confirm = "Horizontal.confirm" if horizontal else "confirm"
    ledger = (BASE / "Ledger.lean").read_text()
    item = re.search(rf"⟨{n},{row['step']},⟨[^\n]+?\),?⟩", ledger)
    if not item or not item.group().endswith(f"({row['dx']},{row['dy']})⟩"):
        raise ValueError("Missing ledger entry")
    create(BASE / f"Checked{n}.lean", f"""import {PREFIX}.{previous}
import {PREFIX}.Ledger
import {PREFIX}.{module}

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace {PREFIX}.Blank.Checked{n}

open KernelMachine

def reading : Compression.Reading :=
  {item.group()}

theorem recorded : reading.Recorded := by
  have joined := {label}
  exact {confirm} reading {off} {span} {count} (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word {n-2}) ({row['step']}+i)) {row['period']} ({row['dx']},{row['dy']}) :=
  (reading.sound (by decide +kernel) recorded).2

end {PREFIX}.Blank.Checked{n}
""")
    return folder


def build(module, log):
    wait()
    cmd = ["lake", "build", PREFIX + "." + module]
    if sys.platform == "darwin":
        cmd = ["/usr/bin/time", "-l", *cmd]
    elif Path("/usr/bin/time").exists() and sys.platform.startswith("linux"):
        cmd = ["/usr/bin/time", "-v", *cmd]
    print(time.strftime("%T"), "building", module, flush=True)
    start = time.monotonic()
    with log.open("a") as f:
        subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, check=True)
    print(time.strftime("%T"), "accepted", module, round(time.monotonic()-start, 2), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    queue = load(HERE / "queue.csv")
    parser.add_argument("n", type=int, choices=tuple(queue))
    parser.add_argument("--logs", type=Path, required=True, help="A separate subdirectory is used per length.")
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--through", type=int, help="Stop after this zero-based part. Omits the final theorem.")
    args = parser.parse_args()
    if ROOT != Path.cwd().resolve():
        parser.error("Run at the repository root")
    n = args.n
    row = load(DATA)[n]
    count = int(row["completed_rights"])
    if (count, int(row["step"]), int(row["period"])) != tuple(
            int(queue[n][k]) for k in ("ledger_completed_rights", "ledger_step", "predicted_period")):
        raise ValueError("Queue and ledger disagree")
    logs = args.logs / str(n)
    logs.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    wait()
    size, off, span, horizontal = margins(n, count, logs, row)
    if queue[n]["calibration"] == "yes":
        folder = f"Finite{n}"
        helper = HERE.parent / "single_right_classification" / "finite.py"
        subprocess.run([sys.executable, "-B", helper, str(n), "--grid", str(size), str(off), str(span),
                        *(["--horizontal"] if horizontal else [])], check=True)
    else:
        folder = chain(n, count, off, span, horizontal, row)
    parts = sorted((BASE / folder).glob("Part*.lean"))
    if len(parts) != (count+STRIDE-1)//STRIDE:
        raise ValueError("Unexpected number of parts")
    if args.through is not None and not 0 <= args.through < len(parts):
        parser.error("--through is outside this proof")
    print(f"Prepared n={n}, {len(parts)} modules, {count} rights, off={off}, span={span}, horizontal={horizontal}", flush=True)
    if args.prepare_only:
        return
    for i, src in enumerate(parts):
        build(f"{folder}.{src.stem}", logs / (src.stem + ".log"))
        if i == args.through:
            return
    build(f"Checked{n}", logs / "final.log")
    print("Kernel-checked blank-start least period", n, row["period"], flush=True)


if __name__ == "__main__":
    main()
