"""Trace the short examples independently of the C++ checks."""
from collections import Counter

HOME = (0, 0, 0)
EAST = (1, 0, 1)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def advance(word, board, p, size=0):
    x, y, d = p
    d = (d + (1 if word[board.get((x, y), 0)] == "R" else -1)) % 4
    x += (0, 1, 0, -1)[d]
    y += (1, 0, -1, 0)[d]
    return (x % size, y % size, d) if size else (x, y, d)


def trace(word, steps, expected_returns, sixth=None):
    p = HOME
    board, visits, seen = {}, Counter(), {(0, 0)}
    returns = []
    first_six = None
    for t in range(1, steps + 1):
        cell = p[:2]
        p = advance(word, board, p)
        board[cell] = (board.get(cell, 0) + 1) % len(word)
        visits[p] += 1
        seen.add(p[:2])
        if len(seen) == 6 and first_six is None:
            first_six = t
        if p == HOME:
            returns.append(t)
        if word == "RLLLLRRR" and t in (4, 32):
            f = HOME
            distance, a, b = {4: (5, 1, 1), 32: (1, 4, 2)}[t]
            for _ in range(distance):
                require(f != EAST, "earlier frozen hit")
                f = advance(word, board, f)
            require(f == EAST and (visits[HOME], visits[f]) == (a, b), "offset witness")
        if word == "LLRR" and t == 9:
            require(len(seen) == 5, "footprint at nine")
    require(returns == expected_returns, word)
    if sixth is not None:
        require(first_six == sixth, "sixth distinct cell")
    print(word, "returns", returns, "sixth distinct cell at", first_six)


def torus():
    rows = ("1200", "1110", "2221", "1002")
    board = {(x, y): int(c) for y, row in enumerate(rows) for x, c in enumerate(row)}
    word = "LLRR"
    degree = Counter()
    for (x, y), s in board.items():
        if s % 2:
            # Corner (x,y) denotes the north-east corner of this cell.
            sw_ne_cut = ((x+y) % 2 == 0) == (word[s] == "L")
            ends = [(x-1, y), (x, y-1)] if sw_ne_cut else [(x, y), (x-1, y-1)]
            for i, j in ends:
                degree[i % 4, j % 4] += 1
    require(all(d % 2 == 0 for d in degree.values()), "odd corner degree")
    path = [HOME]
    while True:
        q = advance(word, board, path[-1], 4)
        if q == HOME:
            break
        require(q not in path and len(path) < 32, "nonclosing contour")
        path.append(q)
    live = board.copy()
    for t, p in enumerate(path, 1):
        cell = p[:2]
        q = advance(word, live, p, 4)
        live[cell] = (live[cell] + 1) % 4
        if q != path[t % len(path)]:
            entries = [e for e in path if e[:2] == cell]
            require(len(entries) == 2 and board[cell] % 2 == 1, "no certificate obstruction")
            print("torus contour", len(path), "first divergence", t, "at", cell,
                  "frozen", path[t % len(path)], "live", q)
            return
    raise ValueError("expected a departure from the contour")


if __name__ == "__main__":
    trace("LLRR", 28, [4, 8, 28], 10)
    trace("LLLLRRRR", 56, [4, 8, 12, 16, 36, 56], 18)
    trace("RLLLLRRR", 32, [4, 24, 28, 32])
    torus()
