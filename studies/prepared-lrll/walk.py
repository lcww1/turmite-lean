"""Independent finite check of the two literal walks and their first four boxes."""
import csv
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def trace_lrll():
    """Start north. Choose cuts by new west columns before checking the times."""
    x = y = heading = record = 0
    tape = {(-1, 0): 3}
    compass = ((0, 1), (1, 0), (0, -1), (-1, 0))
    trace, cuts = [], []
    for t in range(20_000):
        old = tape.get((x, y), 0)
        trace.append((x, y, heading, old))
        if x < record:
            record = x
            if x in (-22, -24, -26, -28, -30):
                cuts.append(t)
            if x == -30:
                break
        heading = (heading + (1 if "LRLL"[old] == "R" else -1)) % 4
        tape[x, y] = (old + 1) % 4
        dx, dy = compass[heading]
        x += dx
        y += dy
    assert len(cuts) == 5 and {r[3] for r in trace} == set(range(4))
    return trace, cuts


def check_reflection(trace):
    """Use direction vectors for RLRR. Compare each pre-turn position, heading and read."""
    x, y, dx, dy = 0, 0, 0, 1
    tape = {(1, 0): 3}
    reflected = ((0, 1), (-1, 0), (0, -1), (1, 0))
    for t, (a, b, heading, index) in enumerate(trace):
        old = tape.get((x, y), 0)
        assert (x, y, dx, dy, old) == (-a, b, *reflected[heading], index), t
        if t == len(trace) - 1:
            break
        dx, dy = (-dy, dx) if "RLRR"[old] == "L" else (dy, -dx)
        tape[x, y] = (old + 1) % 4
        x += dx
        y += dy


def bounds(segment):
    xs, ys, *_ = zip(*segment)
    return min(xs), max(xs), min(ys), max(ys)


def main():
    trace, cuts = trace_lrll()
    check_reflection(trace)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("k,start,stop,moves,start_x,start_y,stop_x,stop_y,heading,"
                  "west,east,south,north,width,height,inclusive_west,"
                  "inclusive_width,inclusive_height").split(","))
    # The published Start05 table includes the next entrance in its box.
    for k, (t, u) in enumerate(zip(cuts, cuts[1:])):
        assert t == 5515 + 1228*k + 64*k*(k-1)
        assert u - t == 1228 + 128*k
        assert trace[t][:3] == (-22-2*k, -13-2*k, 3)
        assert trace[u][:3] == (-24-2*k, -15-2*k, 3)
        w, e, s, n = bounds(trace[t:u])
        assert (w, e, s, n) == (-23-2*k, 20+2*k, -20-2*k, 21+2*k)
        assert bounds(trace[t:u+1]) == (w-1, e, s, n)
        assert (e-w+2, n-s+1) == (45+4*k, 42+4*k)
        out.writerow([k, t, u, u-t, *trace[t][:2], *trace[u][:2], "W",
                      w, e, s, n, e-w+1, n-s+1, w-1, e-w+2, n-s+1])


if __name__ == "__main__":
    main()
