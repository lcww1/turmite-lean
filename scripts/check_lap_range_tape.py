"""Reconstruct lap drifts from singly visited sites on one physical direction tape."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path

DX, DY = (0, 1, 0, -1), (1, 0, -1, 0)


def audit(tape, x, y, heading):
    masks = {}
    sites = set()
    raw = Counter()
    low, high = Counter(), Counter()
    boundary = defaultdict(int)
    at_low, at_high = Counter(), Counter()
    rising, falling, minority = Counter(), Counter(), Counter()
    segments = single_count = double_count = 0

    def flush():
        nonlocal segments, single_count, double_count
        pos, neg, drift = Counter(), Counter(), Counter()
        for (cx, cy), mask in masks.items():
            axis = (cx + cy) % 2
            key = (axis, cy if axis else cx)
            # Even sites exit horizontally, odd sites vertically.
            bits = (1, 4) if axis else (2, 8)
            if mask == bits[0]:
                pos[key] += 1
                drift[key] += 1
                single_count += 1
            elif mask == bits[1]:
                neg[key] += 1
                drift[key] -= 1
                single_count += 1
            elif mask == bits[0] | bits[1]:
                pos[key] += 1
                neg[key] += 1
                double_count += 1
            else:
                raise ValueError("incompatible exits at a site")
        for k in pos.keys() | neg.keys():
            d = drift[k]
            boundary[k] += d
            if boundary[k] != raw[k]:
                raise ValueError("singleton drift disagrees with chronological traffic")
            at_low[k] = min(at_low[k], boundary[k])
            at_high[k] = max(at_high[k], boundary[k])
            rising[k] += max(0, d)
            falling[k] += max(0, -d)
            minority[k] = max(minority[k], min(pos[k], neg[k]))
        masks.clear()
        segments += 1

    for d in tape:
        if d >= 4 or d % 2 == heading % 2:
            raise ValueError("invalid physical turn")
        cell = x, y
        sites.add(cell)
        mask = masks.get(cell, 0)
        if mask & (1 << d):
            raise ValueError("directed departure repeated within a lap")
        masks[cell] = mask | (1 << d)
        k = (0, x) if d % 2 else (1, y)
        raw[k] += 1 if d < 2 else -1
        low[k] = min(low[k], raw[k])
        high[k] = max(high[k], raw[k])
        x, y, heading = x + DX[d], y + DY[d], d
        if (x, y, heading) == (0, 0, 0):
            flush()
    if masks:
        flush()
    if single_count + 2 * double_count != len(tape):
        raise ValueError("wrong number of reconstructed departures")
    return dict(sites=len(sites), segments=segments, single_passes=single_count,
                double_passes=double_count, R=sum(high.values())-sum(low.values()),
                B=sum(at_high.values())-sum(at_low.values()), H=sum(minority.values()),
                Q=sum(max(rising[k], falling[k]) for k in boundary))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("tape", type=Path)
    cli.add_argument("x", type=int)
    cli.add_argument("y", type=int)
    cli.add_argument("heading", type=int, choices=range(4))
    args = cli.parse_args()
    result = audit(args.tape.read_bytes(), args.x, args.y, args.heading)
    print(" ".join(f"{key}={value}" for key, value in result.items()))
