#!/usr/bin/env python3
"""Replay individual proof modules with leanchecker and record exact artifact digests.

The default is one process per module in series. Named source and olean pairs
can be resumed from the same log directory. Use --force to repeat every check.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time

from control import wait
from replay import BASE, HERE, PREFIX, ROOT, load

LIB = Path(".lake/build/lib/lean")
CORE = [
    "Onset", "LowIndex",
    "Fused.Fast", "Fused.Slices", "Fused.Step", "Fused.Zip", "Fused.Delta",
    "Fused.Start13", "Fused.End13", "Fused.Part000", "Fused.Part001", "Fused.Example",
]


def digest(path):
    result = sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            result.update(block)
    return result.hexdigest()


def modules_for(n, queue):
    folder = ("Finite" if queue[n]["calibration"] == "yes" else "Rolling") + str(n)
    parts = sorted((BASE / folder).glob("Part*.lean"))
    count = int(queue[n]["ledger_completed_rights"])
    if len(parts) != (count+983039)//983040:
        raise ValueError(f"Missing or unexpected proof parts for {n}")
    return [*(f"{folder}.{part.stem}" for part in parts), f"Checked{n}"]


def verify(module, logs, force):
    wait()
    full = f"{PREFIX}.{module}"
    source = Path(*full.split(".")).with_suffix(".lean")
    artifact = LIB / source.with_suffix(".olean")
    keys = {"module": full, "source_sha256": digest(source), "olean_sha256": digest(artifact)}
    log = logs / (module + ".log")
    receipt = logs / (module + ".json")
    if not force and receipt.is_file() and log.is_file():
        previous = json.loads(receipt.read_text())
        if all(previous.get(k) == v for k, v in keys.items()) and previous.get("log_sha256") == digest(log):
            print(time.strftime("%T"), "already replayed", module, flush=True)
            return
    cmd = ["lake", "env", "leanchecker", "--verbose", full]
    if sys.platform == "darwin":
        cmd = ["/usr/bin/time", "-l", *cmd]
    elif Path("/usr/bin/time").exists() and sys.platform.startswith("linux"):
        cmd = ["/usr/bin/time", "-v", *cmd]
    print(time.strftime("%T"), "checking", module, flush=True)
    start = time.monotonic()
    with log.open("w") as f:
        subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, check=True)
    elapsed = round(time.monotonic()-start, 3)
    if f"replaying {full}" not in log.read_text().splitlines():
        raise ValueError(f"Missing replay receipt in {log}")
    if keys["source_sha256"] != digest(source) or keys["olean_sha256"] != digest(artifact):
        raise ValueError(f"Inputs changed during replay of {full}")
    keys.update({"wall_s": elapsed, "log_sha256": digest(log)})
    tmp = receipt.with_suffix(".tmp")
    tmp.write_text(json.dumps(keys, indent=2) + "\n")
    tmp.replace(receipt)
    print(time.strftime("%T"), "replayed", module, elapsed, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lengths", type=int, nargs="*")
    parser.add_argument("--logs", required=True, type=Path)
    parser.add_argument("--core", action="store_true", help="Replay the checker, examples, onset lemmas and index.")
    parser.add_argument("--pilot", action="store_true", help="Replay the five-case reduction module.")
    parser.add_argument("--progress", type=int, nargs="+", help="Replay a combined reduction for these extra lengths.")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if Path.cwd().resolve() != ROOT:
        parser.error("Run at the repository root")
    queue = load(HERE / "queue.csv")
    todo = CORE.copy() if args.core else []
    for n in args.lengths:
        todo.extend(modules_for(n, queue))
    if args.pilot:
        todo.append("LowPilot")
    if args.progress:
        extra = [n for n in queue if n in args.progress and queue[n]["calibration"] == "no"]
        if len(extra) != len(args.progress):
            parser.error("Each progress length must be unique, non-pilot and in the queue")
        todo.append("LowAfter" + "_".join(map(str, extra)))
    if not todo or len(set(todo)) != len(todo):
        parser.error("Choose at least one target and avoid duplicate lengths")
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    args.logs.mkdir(parents=True, exist_ok=True)
    for mod in todo:
        verify(mod, args.logs, args.force)
    print("All requested modules replayed", len(todo), flush=True)


if __name__ == "__main__":
    main()
