"""Generate exact integer potentials for the opposite-corner theorem."""

from collections import deque
from pathlib import Path


def arcs(p, t):
    for start in range(4):
        u = p
        flags = t % 4
        h = 0
        pay = [int(p // 5**start % 5 in (0, 4))] * 4
        for j in range(5):
            i = (start + j) % 4
            r = u // 5**i % 5
            u += (1 if r < 4 else -4) * 5**i
            if r == 4 and i in (0, 2):
                b = 1 << (i // 2)
                if j:
                    flags |= b
                    h += b
                else:
                    flags &= 3 - b
            if bool(j) == (r in (0, 4)):
                break
            pay[i] -= 1
        else:
            raise ValueError
        k = t // 4
        k = k if h == 0 else h if k == 0 else 3
        x, y = pay[0], pay[2]
        assert min(pay) >= 0
        yield (
            (u, 4 * k + flags),
            (x + y - 2 * h.bit_count(), 3 * x + 4 * y, 4 * x + 3 * y),
        )


def potentials():
    d = {(0, 0): (0, 0, 0)}
    q = deque(d)
    while q:
        u = q.popleft()
        for v, c in arcs(*u):
            z = tuple(a + b for a, b in zip(d[u], c))
            if v in d:
                z = tuple(map(min, z, d[v]))
            if d.get(v) != z:
                d[v] = z
                q.append(v)
    return d


def make():
    d = potentials()
    print("reachable", len(d), "phases", len({p for p, t in d}))
    print("ranges", [(min(t), max(t)) for t in zip(*d.values())])
    for t in range(16):
        if (156, t) in d:
            print("final", t, d[156, t])
    data = []
    for p in range(625):
        for t in range(16):
            if (p, t) not in d:
                data.append(0)
                continue
            a, b, c = d[p, t]
            assert 0 < a + 8 < 64 and 0 <= b < 64 and 0 <= c < 64
            data.append((a + 8) + 64 * b + 4096 * c)
    src = ["namespace Corners", "def chunk : Nat → Nat"]
    for j in range(0, len(data), 400):
        v = sum(x << (18 * i) for i, x in enumerate(data[j : j + 400]))
        src.append(f"  | {j // 400} => 0x{v:x}")
    Path("Prices.lean").write_text("\n".join(src + ["  | _ => 0", "end Corners", ""]))
    src = [
        "import LocalModel",
        "namespace Corners",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 16000000",
    ]
    for j in range(0, 625, 25):
        src.append(f"theorem part{j} : Segment {j} 25 := segment (by decide +kernel)")
    t = "part600"
    for j in range(575, -1, -25):
        t = f"(merge part{j} {t})"
    Path("Checked.lean").write_text(
        "\n".join(src + ["theorem checked : Segment 0 625 := " + t, "end Corners", ""])
    )


if __name__ == "__main__":
    make()


def extra():
    from collections import deque

    d = {(0, 0): 0}
    q = deque(d)
    while q:
        p, t = q.popleft()
        for start in range(4):
            u = p
            w = [0] * 4
            hit = 0
            pay = [int(p // 5**start % 5 in (0, 4))] * 4
            for j in range(5):
                i = (start + j) % 4
                r = u // 5**i % 5
                u += (1 if r < 4 else -4) * 5**i
                if r == 4:
                    w[i] += 1
                    if i == 0 and j:
                        hit = 1
                if bool(j) == (r in (0, 4)):
                    break
                pay[i] -= 1
            else:
                raise ValueError
            v = u, min(2, t + hit)
            a = d[p, t] + sum(pay) + pay[0] + pay[1] + w[1] - w[0]
            if a < d.get(v, 10000):
                d[v] = a
                q.append(v)
    print(
        "single",
        len(d),
        min(d.values()),
        max(d.values()),
        [d[156, i] for i in range(3)],
    )
    assert -8 < min(d.values()) and max(d.values()) < 56 and d[156, 2] == 21
    data = [d.get((p, i), -8) + 8 for p in range(625) for i in range(3)]
    src = ["namespace Corners", "def costBlock : Nat → Nat"]
    for j in range(0, len(data), 375):
        v = sum(x << (6 * i) for i, x in enumerate(data[j : j + 375]))
        src.append(f"  | {j // 375} => 0x{v:x}")
    Path("SinglePrices.lean").write_text(
        "\n".join(src + ["  | _ => 0", "end Corners", ""])
    )


if __name__ == "__main__":
    extra()
