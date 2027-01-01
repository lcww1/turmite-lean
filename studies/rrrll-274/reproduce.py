#!/usr/bin/env python3
"""Optional search replay. The Lean checker does not call this program."""
from pathlib import Path
import os
import re
import resource
import subprocess
import tempfile

here = Path(__file__).resolve().parent

def records(name):
    for text in re.findall(r'def [tz]\d+ : List Row := rowData "([^"]+)"', (here / name).read_text()):
        yield from text.split(";")

def replay():
    seed = "\n".join(records("Compact.lean")) + "\n"
    expected = "".join(s+"\n" for i in range(11) for s in records(f"Roster{i}.lean"))
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp) / "search"
        subprocess.run([os.environ.get("CXX", "g++"), "-O3", "-std=c++17",
                        str(here / "search.cpp"), "-o", str(exe)], check=True)
        low, high = resource.getrlimit(resource.RLIMIT_STACK)
        target = 64 * 1024**2
        if low != resource.RLIM_INFINITY and low < target:
            resource.setrlimit(resource.RLIMIT_STACK, (target if high == resource.RLIM_INFINITY else min(target, high), high))
        result = subprocess.run([str(exe)], input=seed, text=True, stdout=subprocess.PIPE, check=True)
        if result.stdout != expected:
            raise SystemExit("Different search output. Check the compiler and standard library version.")
    print("All 105206 new rows reproduced byte for byte.")

if __name__ == "__main__":
    replay()
