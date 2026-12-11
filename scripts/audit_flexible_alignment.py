"""Recount the two alignments by directly grouping the signed words on each line."""
import argparse
import csv
from collections import defaultdict
from hashlib import sha256
from pathlib import Path

# plateau opening: (closing clock, whole-gap direction digest)
WINDOWS = {
    332: (1072, "6c303f5d93b4368fe78e5bb2ff27760135540049b52940816721e515ec062dbd"),
    912684372: (918383096, "7e00a1d7ecc7925d9a820645ccae9e1572ef4e1cb2989e28d92cb9f7fe1eac8a"),
    13812255476: (13843997920, "06d5e371a06f863c9cc66a48fc68b735e54372074509f0adaa9e640470e06952"),
    24802392524: (24857629432, "3b5924a56ef79ffed5fec8e2e8da80f89b9413067bd8baf02ad2c3c799b18a2e"),
}


def recount(tape, x, y, heading):
    width = 8192
    cells = bytearray(width * width)
    pos = (y + width//2)*width + x + width//2
    delta = (width, 1, -width, -1)
    streams = defaultdict(bytearray)
    for d in tape:
        if (heading - d) % 2 != 1:
            raise ValueError("invalid turn")
        state = cells[pos]
        phase = state % 4
        if phase == 0:
            state = d*4 + 1
        elif phase == 1:
            state += d*16 + 1
        else:
            old = (state >> (2 if phase == 2 else 4)) & 3
            if d == old:
                key = (0, pos % width) if d % 2 else (1, pos // width)
                streams[key].append(d < 2)
            elif (d - old) % 4 != 2:
                raise ValueError("departures at a cell changed axis")
            state = state + 1 if phase == 2 else 0
        cells[pos] = state
        pos += delta[d]
        heading = d

    raw = flexible = signed = 0
    for word in streams.values():
        n = len(word)
        raw += n
        signed += abs(2*sum(word)-n)
        # Cost of a singleton is one. An equal pair costs two.
        first = n % 2 + 2*sum(a == b for a, b in zip(word[::2], word[1::2]))
        second = 1 + (n-1) % 2 + 2*sum(a == b for a, b in zip(word[1::2], word[2::2]))
        flexible += min(first, second)
    return raw, flexible, signed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("replay", type=Path, help="output of replay_alignment_windows.cpp")
    args = parser.parse_args()
    for row in (args.replay/"windows.txt").read_text().splitlines():
        start, left, right, area, x, y, heading = map(int, row.split())
        end, digest = WINDOWS[start]
        data = (args.replay/f"{start}.bin").read_bytes()
        if len(data) != right-left or sha256(data).hexdigest() != digest:
            raise ValueError(f"wrong direction tape at {start}")
        tape = memoryview(data)
        intervals = [("plateau", tape[start-left:end-left], (0, 0, 0)),
                     ("gap", tape, (x, y, heading))]
        if start == 24802392524:
            with (args.replay/f"{start}.corner-laps.csv").open() as f:
                corner_laps = list(csv.DictReader(f))
            if corner_laps != [dict(lap_start=str(start), lap_end="24802581512", corner_departures="6")]:
                raise ValueError("unexpected lap with corner departures")
            intervals.append(("corner-free", tape[24802581512-left:end-left], (0, 0, 0)))
        for kind, tape, pose in intervals:
            b, f, p = recount(tape, *pose)
            print(start, kind, f"m={area} B={b} F={f} P={p}", flush=True)


if __name__ == "__main__":
    main()
