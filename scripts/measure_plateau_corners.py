"""Measure the corner budget over the retained 897 blank LLRR tours."""
from collections import Counter
from hashlib import sha256

DIRECTIONS = ((0, 1), (1, 0), (0, -1), (-1, 0))
POSE_SHA256 = "9eeb40002b39d0c849ecc37d3c559ada64732562133eddbb6e6cfe6ffe72a400"


def corners(counts):
    result = []
    for x, y in counts:
        absent = [(x + dx, y + dy) not in counts for dx, dy in DIRECTIONS]
        if any(absent[k] and absent[(k + 1) % 4] for k in range(4)):
            result.append((x, y))
    return result


def budget(counts, sites):
    assert all(counts[c] in (1, 2) for c in sites)
    return sum(2 - counts[c] for c in sites)


def main():
    counts = Counter()
    digest = sha256()
    digest.update(b"0 0 0 0\n")
    x = y = heading = time = 0
    unchanged = touched = 0
    for tour in range(897):
        opening_area = len(counts)
        sites = corners(counts)
        initial = budget(counts, sites)
        start = time
        visits = Counter()
        while True:
            cell = x, y
            visits[cell] += 1
            heading = (heading + (-1 if counts[cell] % 4 < 2 else 1)) % 4
            counts[cell] += 1
            dx, dy = DIRECTIONS[heading]
            x, y = x + dx, y + dy
            time += 1
            digest.update(f"{time} {x} {y} {heading}\n".encode())
            if (x, y, heading) == (0, 0, 0):
                break
        if len(counts) == opening_area:
            unchanged += 1
            departures = sum(visits[c] for c in sites)
            final = budget(counts, sites)
            assert initial == final + departures
            touched += departures > 0
            if tour == 39:
                print(f"Tour 39, moves {start}–{time}, {len(sites)} corners, "
                      f"budget {initial} to {final}, {departures} corner departures.")
    assert time == 26908 and digest.hexdigest() == POSE_SHA256
    print(f"{unchanged} fixed-footprint laps, {touched} with corner departures, "
          f"{unchanged-touched} without. Full pose SHA-256 {digest.hexdigest()}.")


if __name__ == "__main__":
    main()
