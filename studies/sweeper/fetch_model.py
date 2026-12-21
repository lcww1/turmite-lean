"""Retrieve T.S. McNamara's pinned model and join proofs and check every input."""
import hashlib
import os
from pathlib import Path
from urllib.request import urlopen
from concurrent.futures import ThreadPoolExecutor
import time

root = Path(__file__).resolve().parent
dest = root / "lean"
upstream = "https://raw.githubusercontent.com/timClicks/turmite-autoresearch/"
model = "9f933d66bcbdf405a81095a7c95a655773cf95b4/experiments/archive/2026-10-rlrlll-macro-transition/lean/"
joins = "7ee107391a15b6ab7bdd7b28ebbfd3288c4457c0/experiments/active/2026-12-record-speed/scripts/"
cache = os.environ.get("SWEEPER_SOURCES")

def fetch(line):
    expected, name = line.split()
    target = dest / name
    if target.is_file():
        raw = target.read_bytes()
    elif cache:
        raw = (Path(cache) / name).read_bytes()
    else:
        url = upstream + (joins if name == "RecordJoins.lean" else model) + name
        for i in range(3):
            try:
                with urlopen(url, timeout=60) as response:
                    raw = response.read()
                break
            except OSError:
                if i == 2:
                    raise
                time.sleep(2**i)
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError(f"Unexpected source digest for {name}")
    if not target.exists():
        with target.open("xb") as f:
            f.write(raw)
    return name

if __name__ == "__main__":
    with ThreadPoolExecutor(max_workers=4) as pool:
        names = list(pool.map(fetch, (root / "upstream.sha256").read_text().splitlines()))
    print("Pinned files verified", len(names))
