#!/usr/bin/env python3
"""Optional reconstruction of the extra rows using the published 225 tables."""
from pathlib import Path
import os
import re
import resource
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent

def data(pattern, count):
    for i in range(count):
        text = (here / pattern.format(i)).read_text()
        for b in re.findall(r'def [tz]\d+ : List Row := rowData "([^"]+)"', text):
            yield from b.split(';')

def main():
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for filename, pattern, count in [('base','Compact.lean',1), ('prior','Roster{}.lean',11),
                                         ('new','Batch{}.lean',24), ('extend12','Table{}.lean',25)]:
            with (work / filename).open("w") as dest:
                for line in data(pattern,count):
                    print(line,file=dest)
        opts = []
        if sys.platform == "darwin":
            opts.append("-Wl,-stack_size,0x4000000")
        else:
            low, high = resource.getrlimit(resource.RLIMIT_STACK)
            size = 64*1024**2
            if low != resource.RLIM_INFINITY and low < size:
                resource.setrlimit(resource.RLIMIT_STACK,
                    (size if high == resource.RLIM_INFINITY else min(size,high),high))
        subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++17",*opts,
                       str(here / "frontier.cpp"),"-o","search"], cwd=work,check=True)
        subprocess.run(["./search"],cwd=work,check=True)
        with (work / "wide9").open() as stream:
            for num, row in enumerate(data("Sheet{}.lean", 53),1):
                if stream.readline()!=row+"\n":
                    raise ValueError(f"row {num} differs")
            if stream.read(1):
                raise ValueError("extra rows")
        print(f"All {num} rows reproduced byte for byte.")

if __name__=="__main__":
    main()
