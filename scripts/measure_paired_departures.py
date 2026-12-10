"""Ordered local pairs on maximal discovery-free blocks of complete blank LLRR laps."""
import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction

from measure_plateau_corners import DIRECTIONS
from measure_interior_duration import replay


@dataclass
class Window:
    start: int
    end: int
    first_lap: int
    laps: int
    area: int
    span: int


def walk(limit):
    counts = {}
    cell, heading = (0, 0), 0
    for _ in range(limit):
        x, y = cell
        colour = counts.get(cell, 0)
        fresh = cell not in counts
        new = (heading + (-1 if colour < 2 else 1)) % 4
        counts[cell] = (colour + 1) % 4
        dx, dy = DIRECTIONS[new]
        dest = x + dx, y + dy
        yield cell, heading, new, dest, fresh
        cell, heading = dest, new


def windows(limit):
    start = lap = area = 0
    columns, rows = set(), set()
    gained = False
    block = None
    complete = []
    for time, (c, _, new, dest, fresh) in enumerate(walk(limit), 1):
        if fresh:
            area += 1
            columns.add(c[0])
            rows.add(c[1])
            gained = True
            if block is not None:
                complete.append(block)
                block = None
        if dest == (0, 0) and new == 0:
            if not gained:
                if block is None:
                    block = Window(start, time, lap, 0, area, max(len(columns), len(rows)))
                block.end = time
                block.laps += 1
            start, lap, gained = time, lap + 1, False
    return complete, lap, block


class Pairs:
    def __init__(self):
        self.slots = {}
        self.visits = Counter()
        self.faults = 0
        self.signed = Counter()
        self.column_bias = Counter()

    def read(self, cell, heading, new):
        j = self.visits[cell] % 4
        self.visits[cell] += 1
        key = cell, j % 2
        dx, dy = DIRECTIONS[new]
        line = (0, cell[0]) if dx else (1, cell[1])
        self.column_bias[line] += dx + dy
        if j < 2:
            self.slots[key] = heading, new
        else:
            old_heading, old_exit = self.slots.pop(key)
            mismatch = heading != old_heading
            assert new == (old_exit if mismatch else (old_exit + 2) % 4)
            if mismatch:
                self.faults += 1
                self.signed[line] += dx + dy

    def result(self, block):
        signed = sum(map(abs, self.signed.values()))
        variation = sum(map(abs, self.column_bias.values()))
        unmatched = len(self.slots)
        duration = block.end - block.start
        assert duration <= block.span * variation
        assert variation <= 2 * signed + unmatched <= 2 * self.faults + unmatched
        assert unmatched <= 2 * len(self.visits) <= 2 * block.area
        return block, self.faults, signed, unmatched, variation


def evaluate(limit, blocks):
    if not blocks:
        return []
    i = 0
    results = []
    for t, (c, h, e, _, _) in enumerate(walk(limit)):
        block = blocks[i]
        if t == block.start:
            pairs = Pairs()
        if block.start <= t < block.end:
            pairs.read(c, h, e)
            if t + 1 == block.end:
                results.append(pairs.result(block))
                i += 1
                if i == len(blocks):
                    break
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--steps", type=int, default=2_000_000)
    parser.add_argument("--holdout-from", type=int, default=None,
                        help="report separately blocks opening on or after this move")
    args = parser.parse_args()
    if args.steps < 1:
        parser.error("--steps must be positive")
    # Compare every departure cell and incoming heading to the frozen-pose replay.
    _, path, _ = replay()
    old = 0
    for i, (c, h, e, dest, _) in enumerate(walk(len(path))):
        assert c == path[i] and h == old
        assert dest == (path[i+1] if i+1 < len(path) else (0, 0))
        old = e
    assert old == 0
    record = Window(23160, 25608, 778, 106, 730, 32)
    print("Retained 106-lap interval", evaluate(record.end, [record])[0])
    blocks, laps, censored = windows(args.steps)
    rows = evaluate(args.steps, blocks)
    print(f"{args.steps} moves, {laps} complete laps, {len(rows)} fully bracketed plateaus")
    if censored:
        print("Right-censored block excluded:", censored)
    if args.holdout_from is not None:
        rows = [r for r in rows if r[0].start >= args.holdout_from]
        print(f"Holdout from {args.holdout_from}, {len(rows)} complete blocks")
    if not rows:
        return
    long_blocks = sum(r[0].end-r[0].start > 4*r[0].area for r in rows)
    needs_cancellation = sum(r[1] > 2*r[0].area for r in rows)
    print(f"{long_blocks} exceed 4 times area in moves; {needs_cancellation} exceed "
          "twice area before signed cancellation")
    misses = [r for r in rows if r[2] > 2*r[0].area]
    print(f"Signed pairs above twice opening area: {len(misses)}")
    if misses:
        print("First counterexample:", misses[0])
    print("Fields after window: mismatched pairs, absolute signed pairs by line, "
          "unpaired reads, absolute exit imbalance by line")
    print("Longest:", max(rows, key=lambda r: r[0].end - r[0].start))
    for name, idx in (("mismatches", 1), ("signed pairs", 2), ("line imbalance", 4)):
        worst = max(rows, key=lambda r: Fraction(r[idx], r[0].area))
        ratio = Fraction(worst[idx], worst[0].area)
        above = sum(r[idx] > r[0].area for r in rows)
        print(f"Maximum {name}/area = {ratio} ({float(ratio):.4f}); "
              f"{above} blocks exceed one; witness {worst}")


if __name__ == "__main__":
    main()
