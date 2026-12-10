"""Replay the six complete-lap plateaus whose raw failed pairs exceed twice the area."""
import argparse
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

from measure_paired_departures import walk
from measure_plateau_corners import DIRECTIONS


@dataclass(frozen=True)
class Plateau:
    start: int
    end: int
    area: int
    first_lap: int
    laps: int
    digest: str


PLATEAUS = (
    Plateau(332, 1072, 64, 25, 63,
            "dabd608994d2938a423caee2fc4ccfa692198ca155b6c34df7e2aa00b2e0cc03"),
    Plateau(25158956, 25614472, 44880, 247025, 4939,
            "68195a3912a7019550826672c7a23d35ad8f3d658af3ba8fc0b4920b7943db2c"),
    Plateau(40292396, 40976080, 59300, 365399, 7357,
            "a90e2c05a32e600a598bff93a7759ea50393cf51f57b66aaa9a2f23d8057c941"),
    Plateau(55420940, 56198696, 71500, 480605, 6901,
            "d67fe9eab493c003fe95d275d00499ffb07a58646d470ae6fe384025b113f24d"),
    Plateau(88586476, 89655128, 94168, 708411, 8535,
            "8b2552f92c3569d431102782f38de1d543f4bc09dd7433be995cde77bd22a997"),
    Plateau(102948508, 103847544, 102620, 804953, 7879,
            "6a480777f26cf2f7589afafd894d2c79083496270a01e2bf397ad71d12413529"),
)


def replay(plateaus):
    blocks = iter(plateaus)
    block = next(blocks)
    area = laps = 0
    data = bytearray()
    for clock, (cell, heading, exit_dir, dest, fresh) in enumerate(walk(plateaus[-1].end)):
        if clock == block.start:
            assert (cell, heading, area, laps) == ((0, 0), 0, block.area, block.first_lap)
        if clock >= block.start:
            assert not fresh
            data.append(exit_dir)
        area += fresh
        laps += (dest, exit_dir) == ((0, 0), 0)
        if clock + 1 == block.end:
            assert (dest, exit_dir, laps) == ((0, 0), 0, block.first_lap + block.laps)
            yield block, data
            block = next(blocks, None)
            if block is None:
                return
            data = bytearray()


def expected_alternating(visits):
    # Shuffle exit signs within the observed left-turn slots, and independently
    # within the right-turn slots of this cell. Every full quartet has one
    # odd and one even slot of each turn type. Sample without replacement.
    counts = Counter(visits)
    lpos, lneg = counts[(False, 1)], counts[(False, -1)]
    rpos, rneg = counts[(True, 1)], counts[(True, -1)]
    left, right = lpos + lneg, rpos + rneg
    return (len(visits) // 4 * 2 * lpos * lneg * rpos * rneg
            / (left * (left - 1) * right * (right - 1)))


def measure(data, clock_start, cell, heading):
    site_reads = defaultdict(list)
    site_surplus = Counter()
    line_streams = defaultdict(list)
    latest_reads = defaultdict(list)
    alternating = two_double_visits = laps = 0
    first_example = None
    for clock, d in enumerate(data, clock_start):
        sign = 1 if d < 2 else -1
        slot = len(site_reads[cell]) % 4
        assert (d - heading) % 4 in (1, 3)
        site_reads[cell].append(((d - heading) % 4 == 1, sign))
        quartet = latest_reads[cell]
        quartet.append((clock, laps, heading, d))
        if slot >= 2:
            _, _, old_heading, old_exit = quartet[slot - 2]
            assert d == (old_exit if heading != old_heading else (old_exit + 2) % 4)
            if d == old_exit:
                key = (d % 2, cell[0] if d % 2 else cell[1])
                line_streams[key].append(sign)
                site_surplus[cell] += sign
        if slot == 3:
            a, b, c, e = quartet
            if (b[3], c[3], e[3]) == ((a[3] + 2) % 4, a[3], b[3]):
                alternating += 1
                two_double_visits += a[1] == b[1] and c[1] == e[1] and b[1] != c[1]
                if first_example is None:
                    first_example = dict(cell=cell, clocks=[v[0] for v in quartet],
                                         arrivals="".join("NESW"[v[2]] for v in quartet),
                                         exits="".join("NESW"[v[3]] for v in quartet))
            quartet.clear()
        dx, dy = DIRECTIONS[d]
        cell, heading = (cell[0] + dx, cell[1] + dy), d
        laps += (cell, heading) == ((0, 0), 0)
    raw = sum(map(len, line_streams.values()))
    p = sum(abs(sum(s)) for s in line_streams.values())
    adjacent = flexible = 0
    for s in line_streams.values():
        fixed = sum(abs(sum(s[i:i+2])) for i in range(0, len(s), 2))
        shifted = 1 + sum(abs(sum(s[i:i+2])) for i in range(1, len(s), 2))
        adjacent += fixed
        flexible += min(fixed, shifted)
    odd_lines = sum(len(s) % 2 for s in line_streams.values())
    same_sign_pairs = sum(s[i] == s[i+1] for s in line_streams.values() for i in range(0, len(s)-1, 2))
    assert adjacent == 2 * same_sign_pairs + odd_lines
    local = sum(map(abs, site_surplus.values()))
    expected = sum(expected_alternating(v) for v in site_reads.values() if len(v) >= 4)
    assert p <= local <= raw - 2 * alternating and p <= flexible <= adjacent <= raw
    counts = dict(raw=raw, alternating=alternating, after_quartets=raw - 2 * alternating,
                  after_sites=local, after_line_neighbors=adjacent, best_line_neighbors=flexible,
                  P=p, same_sign_pairs=same_sign_pairs, odd_lines=odd_lines,
                  two_double_visits=two_double_visits, expected_under_shuffle=round(expected, 2),
                  first_example=first_example)
    return (cell, heading, laps), counts


def discovery_gaps(limit):
    area = complete = long_gaps = 0
    exceptions = []
    data = bytearray()
    start, opening_heading = (0, 0), 0
    for clock, (cell, heading, d, dest, fresh) in enumerate(walk(limit)):
        if not fresh:
            data.append(d)
            continue
        if area:
            complete += 1
            # At most one failed pair per two departures.
            if len(data) > 4 * area:
                long_gaps += 1
                begin = clock - len(data)
                endpoint, counts = measure(data, begin, start, opening_heading)
                assert endpoint[:2] == (cell, heading)
                if counts["raw"] > 2 * area:
                    exceptions.append(dict(start=begin, end=clock, area=area, **counts))
        area += 1
        start, opening_heading = dest, d
        data.clear()
    return dict(steps=limit, complete=complete, gaps_longer_than_four_areas=long_gaps,
                raw_above_twice_area=exceptions, trailing_old_departures=len(data))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--gap-steps", type=int, help="check all completed physical gaps in a blank prefix")
    mode.add_argument("--small", action="store_true", help="only replay the 64-cell witness")
    parser.add_argument("--trace-dir", type=Path,
                        help="read <opening clock>.bin direction bytes (0=N,1=E,2=S,3=W)")
    args = parser.parse_args()
    if args.gap_steps is not None:
        if args.gap_steps < 1 or args.trace_dir is not None:
            parser.error("--gap-steps requires a positive limit and a replay from blank")
        print(json.dumps(discovery_gaps(args.gap_steps)))
        return
    blocks = PLATEAUS[:1] if args.small else PLATEAUS
    traces = replay(blocks) if args.trace_dir is None else (
        (b, (args.trace_dir / f"{b.start}.bin").read_bytes()) for b in blocks)
    for block, data in traces:
        assert len(data) == block.end - block.start and sha256(data).hexdigest() == block.digest
        endpoint, counts = measure(data, block.start, (0, 0), 0)
        assert endpoint == ((0, 0), 0, block.laps)
        print(json.dumps(dict(start=block.start, end=block.end, area=block.area, **counts)), flush=True)


if __name__ == "__main__":
    main()
