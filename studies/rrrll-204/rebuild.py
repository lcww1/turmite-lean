#!/usr/bin/env python3
"""Rebuild the new rows from the last two certificates. Not part of Lean."""
from pathlib import Path
import os
import re
import sys
import resource
import subprocess
import tempfile

here = Path(__file__).resolve().parent

def records(name):
    for text in re.findall(r'def [tz]\d+ : List Row := rowData "([^"]+)"', (here / name).read_text()):
        yield from text.split(";")

def replay():
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp)
        for filename, modules in [('base', ['Compact.lean']), ('prior', [f'Roster{i}.lean' for i in range(11)])]:
            (path / filename).write_text(''.join(row+'\n' for n in modules for row in records(n)))
        exe = path / "extend"
        subprocess.run([os.environ.get("CXX", "g++"), "-O3", "-std=c++17",
                        *(["-Wl,-stack_size,0x4000000"] if sys.platform == "darwin" else []),
                        str(here / "extend.cpp"), "-o", str(exe)], check=True)
        low, high = resource.getrlimit(resource.RLIMIT_STACK)
        target = 64 * 1024**2
        if sys.platform != "darwin" and low != resource.RLIM_INFINITY and low < target:
            resource.setrlimit(resource.RLIMIT_STACK, (target if high == resource.RLIM_INFINITY else min(target, high), high))
        subprocess.run([str(exe)], cwd=temp, check=True)
        expected = "".join(s+"\n" for i in range(24) for s in records(f"Batch{i}.lean"))
        if (path / 'solution').read_text()!=expected:
            raise SystemExit("Different search output. Check the compiler and standard library version.")
        print("All 239447 rows in the first extension reproduced byte for byte.")
        (path / "new").write_text(expected)
        subprocess.run([str(exe), "interior"], cwd=temp, check=True)
        expected = "".join(s+"\n" for i in range(25) for s in records(f"Table{i}.lean"))
        if (path / 'solution').read_text()!=expected:
            raise SystemExit("Different interior search output.")
    print("All 127520 interior rows reproduced byte for byte.")

if __name__ == "__main__":
    replay()
