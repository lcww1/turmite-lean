#!/usr/bin/env python3
"""Run an explicit bounded batch of pending lengths, with optional module replay.

The queue may be resumed with the same arguments. Keep .lake and the logs.
No existing proof input is retired. Each worker checks one module at a time.
"""
import argparse
import concurrent.futures
import os
from pathlib import Path
import subprocess
import sys
import time

from control import wait
from replay import HERE, PREFIX, ROOT, load


def run(log, *cmd):
    wait()
    log.parent.mkdir(exist_ok=True, parents=True)
    print(time.strftime("%T"), *cmd, flush=True)
    with log.open("a") as f:
        subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, check=True)


def script(log, file, *args):
    run(log, sys.executable, "-B", HERE / file, *args)


def audit(logs, tag, *args):
    script(logs / f"audit-{tag}.log", "audit.py", "--logs", logs / "audit", *args)


def core(logs, verify=True):
    # Build shared dependencies before different workers begin their rows.
    log = logs / "core.log"
    if verify:
        helper = HERE.parent / "single_right_classification" / "finite.py"
        run(log, sys.executable, "-B", helper, "13", "--stride", "9000")
    for mod in ("LowIndex", "Onset", "Fused.End13", "Fused.Example" if verify else "JoinFinite"):
        run(log, "lake", "build", f"{PREFIX}.{mod}")
    if verify:
        audit(logs, "core", "--core")


def length(logs, n, verify=True):
    script(logs / f"run-{n}.log", "replay.py", str(n), "--logs", logs / "build")
    if verify:
        audit(logs, n, str(n))


def pilot(logs, verify=True):
    run(logs / "pilot.log", "lake", "build", f"{PREFIX}.LowPilot")
    if verify:
        audit(logs, "pilot", "--pilot")


def progress(logs, extra, verify=True):
    tag = "after-" + "-".join(map(str, extra))
    script(logs / (tag + ".log"), "progress.py", *map(str, extra))
    if verify:
        audit(logs, tag, "--progress", *map(str, extra))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lengths", nargs="+", type=int, help="Distinct entries from queue.csv")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--logs", type=Path, required=True)
    parser.add_argument("--verify", action="store_true", help="Also replay every new module with leanchecker")
    parser.add_argument("--memory-guard", action="store_true", help="Defer new modules on elevated macOS memory pressure")
    parser.add_argument("--pause-file", type=Path, help="Wait while this file exists")
    parser.add_argument("--stop-file", type=Path, help="Stop at the next module boundary if this file exists")
    parser.add_argument("--reduce", action="store_true", help="Build the arithmetic reduction for this batch, including the five pilots")
    args = parser.parse_args()
    queue = load(HERE / "queue.csv")
    cases = [n for n in queue if n in args.lengths]
    extra = [n for n in cases if queue[n]["calibration"] == "no"]
    if len(cases) != len(args.lengths) or args.jobs < 1:
        parser.error("Supply distinct lengths from queue.csv and a positive worker limit")
    if Path.cwd().resolve() != ROOT:
        parser.error("Run at the repository root")
    if args.reduce and len(cases)-len(extra) != 5:
        parser.error("--reduce expects all five calibration lengths in this batch")
    os.environ["LEAN_NUM_THREADS"] = "1"
    if args.memory_guard:
        os.environ["SINGLE_RIGHT_MEMORY_GUARD"] = "1"
    if args.pause_file:
        os.environ["SINGLE_RIGHT_PAUSE"] = str(args.pause_file.resolve())
    if args.stop_file:
        os.environ["SINGLE_RIGHT_STOP"] = str(args.stop_file.resolve())
    core(args.logs, args.verify)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(length, args.logs, n, args.verify) for n in cases]
        try:
            for future in concurrent.futures.as_completed(futures):
                future.result()
        finally:
            for future in futures:
                future.cancel()
    if args.reduce:
        pilot(args.logs, args.verify)
        if extra:
            progress(args.logs, extra, args.verify)
    print("Completed", cases, flush=True)


if __name__ == "__main__":
    main()
