"""Replay the 897 blank LLRR laps and compare observed durations with opening-field bounds."""
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from heapq import heappop, heappush

from measure_plateau_corners import DIRECTIONS, POSE_SHA256, corners


def neighbour(cell, side):
    dx, dy = DIRECTIONS[side]
    return cell[0] + dx, cell[1] + dy


def credit(cell, counts, vertical, horizontal):
    entry, exit_side = ((horizontal, vertical) if sum(cell) % 2 else
                        (vertical, horizontal))
    # A head avoiding the entry neighbour travels in direction 'entry'.
    free_right = (entry - 1) % 4 == exit_side
    left = (2, 1, 0, 1)[counts[cell] % 4]
    return 2 - left if free_right else left


def visit_caps(opening, carrier, allowance):
    """Use exterior zeros and pairs of previously bounded neighbours (Lean VisitCap)."""
    caps = {}
    queue = []

    def offer(cell):
        if cell not in carrier or cell in caps:
            return
        for v in (0, 2):
            for h in (1, 3):
                vc, hc = neighbour(cell, v), neighbour(cell, h)
                if ((vc in carrier and vc not in caps) or
                        (hc in carrier and hc not in caps)):
                    continue
                bound = credit(cell, opening, v, h) + allowance
                bound += 2 * (caps.get(vc, 0) + caps.get(hc, 0))
                heappush(queue, (bound, cell))

    for cell in carrier:
        offer(cell)
    while queue:
        cap, cell = heappop(queue)
        if cell in caps:
            continue
        caps[cell] = cap
        for side in range(4):
            offer(neighbour(cell, side))
    assert len(caps) == len(carrier)
    return caps


@dataclass
class Lap:
    start: int
    end: int
    fixed: bool
    avoids_corners: bool


def replay():
    counts, path, laps, discoveries = Counter(), [], [], []
    digest = sha256(b"0 0 0 0\n")
    cell, heading = (0, 0), 0
    for _ in range(897):
        start, area = len(path), len(counts)
        sites = set(corners(counts))
        while True:
            if cell not in counts:
                discoveries.append(len(path))
            path.append(cell)
            heading = (heading + (-1 if counts[cell] % 4 < 2 else 1)) % 4
            counts[cell] += 1
            cell = neighbour(cell, heading)
            digest.update(f"{len(path)} {cell[0]} {cell[1]} {heading}\n".encode())
            if (cell, heading) == ((0, 0), 0):
                break
        laps.append(Lap(start, len(path), len(counts) == area, sites.isdisjoint(path[start:])))
    assert len(path) == 26908 and digest.hexdigest() == POSE_SHA256
    return laps, path, discoveries


def runs(laps, corner_free):
    start = None
    for i in range(len(laps) + 1):
        keep = i < len(laps) and laps[i].fixed and (not corner_free or laps[i].avoids_corners)
        if keep and start is None:
            start = i
        if not keep and start is not None:
            yield start, i
            start = None


def check_window(path, start, end, corner_free, closed):
    opening, visits = Counter(path[:start]), Counter(path[start:end])
    carrier = set(opening)
    if corner_free:
        carrier.difference_update(corners(opening))
    allowance = 0 if closed else 4
    caps = visit_caps(opening, carrier, allowance)
    assert visits.keys() <= carrier
    closing = opening + visits
    for cell, count in visits.items():
        assert count <= caps[cell]
        for v in (0, 2):
            for h in (1, 3):
                limit = credit(cell, opening, v, h) + allowance
                limit += 2 * (visits[neighbour(cell, v)] + visits[neighbour(cell, h)])
                charged = count + (credit(cell, closing, v, h) if closed else 0)
                assert charged <= limit
    bound = sum(caps.values())
    assert end - start <= bound
    return len(opening), len(carrier), len(visits), bound


def main():
    laps, path, discoveries = replay()
    print(f"Verified {len(laps)} laps, {len(path)} moves, pose SHA-256 {POSE_SHA256}")
    for corner_free in (True, False):
        records = []
        for a, b in runs(laps, corner_free):
            start, end = laps[a].start, laps[b-1].end
            area, carrier, used, cap = check_window(path, start, end, corner_free, closed=True)
            records.append((a, b, start, end, b-a, end-start, area, carrier, used, cap))
        print("Corner-free" if corner_free else "Fixed footprint")
        print(f"{len(records)} runs, {sum(r[4] for r in records)} laps, "
              f"{sum(r[5] for r in records)} moves")
        print("First five by moves: lap start/stop, clocks, laps, moves, "
              "opening area, allowed cells, used cells, bound")
        for row in sorted(records, key=lambda r: -r[5])[:5]:
            print(*row)
        a, b, *_ = max(records, key=lambda r: r[4])
        print(f"Most laps: {b-a} on [{a}, {b}); "
              f"{sum(lap.end-lap.start == 4 for lap in laps[a:b])} took four moves")
    # Discovery clocks mark the departure, so exclude both discoveries from the gap.
    gap, left, right = max((b-a-1, a, b) for a, b in zip(discoveries, discoveries[1:]))
    area, _, used, cap = check_window(path, left+1, right, False, closed=False)
    print(f"Longest completed discovery gap: {gap} old departures, discovery clocks "
          f"{left} and {right}, {area} opening cells, {used} used, open bound {cap}")
    print(f"Trace ends {len(path)-1-discoveries[-1]} old departures after the last discovery")


if __name__ == "__main__":
    main()
