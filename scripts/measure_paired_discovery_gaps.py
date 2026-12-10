"""Check the signed-pair criterion between consecutive first-ever departures."""
import argparse
from fractions import Fraction

from measure_paired_departures import Pairs, walk


def distances(x, lo, hi):
    # The occupied coordinate lines of the connected opening footprint are consecutive.
    if x < lo:
        return (hi-lo+1)*(lo+hi-2*x)//2
    if x > hi:
        return (hi-lo+1)*(2*x-lo-hi)//2
    return (x-lo)*(x-lo+1)//2 + (hi-x)*(hi-x+1)//2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--steps", type=int, default=2_000_000)
    args = parser.parse_args()
    if args.steps < 1:
        parser.error("--steps must be positive")
    area = complete = above = zero = 0
    left = xmin = xmax = ymin = ymax = 0
    start = (0, 0)
    pairs = Pairs()
    most = longest = None
    for t, (cell, heading, new, dest, fresh) in enumerate(walk(args.steps)):
        if not fresh:
            pairs.read(cell, heading, new)
            continue
        if area:
            length = t-left-1
            change = (distances(cell[0], xmin, xmax) - distances(start[0], xmin, xmax)
                      + distances(cell[1], ymin, ymax) - distances(start[1], ymin, ymax))
            span = max(xmax-xmin+1, ymax-ymin+1)
            signed = sum(map(abs, pairs.signed.values()))
            variation = sum(map(abs, pairs.column_bias.values()))
            unmatched = len(pairs.slots)
            assert length <= change + span*variation
            assert variation <= unmatched + 2*signed and unmatched <= 2*area
            assert change <= 2*area**2
            if signed <= 2*area:
                assert length <= 8*area**2
            row = length, left, t, area, signed
            ratio = Fraction(signed, area)
            if most is None or ratio > most[0]:
                most = ratio, row
            if longest is None or length > longest[0]:
                longest = row
            complete += 1
            zero += length == 0
            above += signed > 2*area
        xmin, xmax = min(xmin, cell[0]), max(xmax, cell[0])
        ymin, ymax = min(ymin, cell[1]), max(ymax, cell[1])
        area += 1
        left, start, pairs = t, dest, Pairs()
    print(f"{args.steps} moves, {complete} completed discovery gaps ({zero} with zero old departures)")
    print(f"{above} exceed twice opening area; {args.steps-left-1} trailing old departures excluded")
    print("Fields: old departures, discovery clocks, opening area, signed pairs")
    print("Longest:", longest)
    print("Maximum signed pairs / area:", most)


if __name__ == "__main__":
    main()
