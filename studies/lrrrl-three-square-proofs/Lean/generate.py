profiles = [
    ((11, 11, 11, 11), (7, 6, 7, 6)),
    ((11, 11, 6, 11), (4, 5, 4, 5)),
    ((11, 6, 11, 6), (4, 5, 4, 5)),
]


def credit(w, i, t, b):
    if t >= 6:
        return 0
    if w == "a" and i == 1 or w == "b" and i == 3:
        return 32 * int(t == 5 and b)
    if w == "a" and i == 3 or w == "b" and i == 1:
        return [1, 2, 2, 2, 8, 16][t] * b
    if w == "a" and i == 2 or w == "d" and i == 0:
        return (64 if w == "a" else 1) * (
            [0, 1, 1, 1, 2, 0][t] * b + int(t == 5 and not b)
        )
    return 0


from functools import cache


def search(n, e, w):
    q = []
    for j, x in enumerate(n):
        L = 2 * (x // 5) + 1
        a = (L + e[j] - e[j - 1]) // 2
        b = L - a
        q += [a, b, x - L - e[j] + a, e[j] - a, 0]
    root = (4, tuple(q))
    result = []

    @cache
    def visit(f, s):
        best = int(f == 4 and all(x == 0 for i, x in enumerate(s) if i % 5 != 4))
        succ = [0] * 4
        for i in range(4) if f == 4 else (f,):
            t = s[5 * i + 4]
            left = t % 5 in [0, 4]
            slot = 5 * i + (0 if left else 2) + int(f != 4)
            if s[slot] == 0:
                continue
            z = list(s)
            z[slot] -= 1
            z[5 * i + 4] += 1
            u = (i + 1) % 4 if left == (f == 4) else 4
            idx, price = visit(u, tuple(z))
            succ[i] = idx
            if price:
                best |= price << credit(w, i, t, f != 4)
        key = f + sum(x << (4 * k + 4) for k, x in enumerate(s))
        result.append((key, best, succ))
        return len(result) - 1, best

    idx, price = visit(*root)
    print(n, e, q, idx, hex(price), sum(bool(y) for x, y, z in result))
    return result


def emit(h, f, arr):
    def packed(row):
        key, price, d = row
        assert key < 2**84 and price < (1 << (width - 148)) and max(d) < 65536
        return key + (price << 148) + sum(x << (84 + 16 * i) for i, x in enumerate(d))

    width = 148 + max(p.bit_length() for a, p, d in arr)
    k = len(arr)
    name = "table" + f

    def tree(lo, hi):
        if hi - lo == 1:
            return hex(
                sum(
                    packed(v) << (width * j)
                    for j, v in enumerate(arr[lo * 32 : lo * 32 + 32])
                )
            )
        mid = (lo + hi) // 2
        return (
            "(if u < "
            + str(mid)
            + " then "
            + tree(lo, mid)
            + " else "
            + tree(mid, hi)
            + ")"
        )

    print(
        f"def {name} (i : Nat) :=\n  let u := i/32\n  let w := {tree(0, (k + 31) // 32)}\n  (w >>> ({width}*(i%32))) % 2^{width}",
        file=h,
    )
    for a in range(0, k, 128):
        b = min(k, a + 128)
        print(
            f"theorem ok{f}{a} : Part f{f} {name} {k} {a} {b} := part (by decide +kernel)",
            file=h,
        )

    def join(L):
        if len(L) == 1:
            return f"ok{f}{L[0]}"
        return "(combine " + join(L[: len(L) // 2]) + " " + join(L[len(L) // 2 :]) + ")"

    print(
        f"theorem ok{f} : Part f{f} {name} {k} 0 {k} := "
        + join(list(range(0, k, 128))),
        file=h,
    )
    bits = hex(arr[-1][1])
    print(
        f"""def bits{f} : Nat := {bits}
theorem attain{f} {{h}} (leg : History f{f} f{f}.root h) : bits{f}.testBit (score f{f} h) = true := by
  have u := covered ok{f} leg {k - 1} (by decide) (by decide +kernel)
  have e : mask ({name} {k - 1}) = bits{f} := by decide +kernel
  rw [e] at u
  exact u
#print axioms attain{f}""",
        file=h,
    )


if __name__ == "__main__":
    for name, profile, w in zip("abd", profiles, "abd", strict=True):
        with open("Face" + name.upper() + ".lean", "w") as h:
            print(
                "import Core\nnamespace Six\nset_option maxRecDepth 10000\nset_option maxHeartbeats 12000000",
                file=h,
            )
            emit(h, name, search(*profile, w))
            print("end Six", file=h)
