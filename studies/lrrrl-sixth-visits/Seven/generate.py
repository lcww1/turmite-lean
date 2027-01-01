from functools import cache

from direct import profiles, histories

def credit(w, i, t, b):
    if (w, i) in [('b', 2),('c', 0)]:
        return int(b and 1 <= t <= 4) + 2 * int(not b and t in (5,10))
    if i in (1,3) and w in 'cd' and not b and t in (5,10):
        return 2 if w=='c' else 1
    return 0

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
        key = f + sum(x << (4 * k + 4 + k // 5) for k, x in enumerate(s))
        result.append((key, best, succ))
        return len(result) - 1, best

    idx, price = visit(*root)
    print(n, e, q, idx, hex(price), sum(bool(y) for x, y, z in result))
    return result


def emit(h, f, arr):
    def packed(row):
        key, price, d = row
        assert key < 2**88 and price < (1 << (width - 160)) and max(d) < 262144
        return key + (price << 160) + sum(x << (88 + 18 * i) for i, x in enumerate(d))

    width = 160 + max(p.bit_length() for a, p, d in arr)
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

    letter=f.upper()
    count=(k+31)//32
    pieces=[]
    defs=[]
    # Small named subtrees keep each reduction local.
    for lo in range(0,count,16):
        tag=f"rows{letter}{lo}"
        pieces.append((lo,tag))
        var="_u" if count-lo==1 else "u"
        defs.append(f"def {tag} ({var} : Nat) : Nat := {tree(lo,min(count,lo+16))}")
    def top(p):
        if len(p)==1:return p[0][1]+" u"
        i=len(p)//2
        return f"(if u < {p[i][0]} then {top(p[:i])} else {top(p[i:])})"
    def output(file,imports,lines):
        with open(file+".lean","w") as stream:
            for imp in imports:print("import "+imp,file=stream)
            print("namespace Seven\nset_option maxRecDepth 12000\nset_option maxHeartbeats 20000000",file=stream)
            print(*lines,sep="\n",file=stream)
            print("end Seven",file=stream)
    defs.append(f"def {name} (i : Nat) :=\n  let u := i/32\n  let w := {top(pieces)}\n  (w >>> ({width}*(i%32))) % 2^{width}")
    output("Table"+letter,["Core"],defs)
    def joined(parts):
        if len(parts)==1:return parts[0]
        z=len(parts)//2
        return "(combine "+joined(parts[:z])+" "+joined(parts[z:])+")"
    imports=[]
    chunks=[]
    for lo in range(0,k,8192):
        hi=min(k,lo+8192)
        lines=[]
        proofs=[]
        for a in range(lo,hi,128):
            b=min(hi,a+128)
            proofs.append(f"ok{f}{a}")
            lines.append(f"theorem ok{f}{a} : Part f{f} {name} {k} {a} {b} := part (by decide +kernel)")
        chunks.append(f"chunk{letter}{lo}")
        lines.append(f"theorem {chunks[-1]} : Part f{f} {name} {k} {lo} {hi} := {joined(proofs)}")
        imports.append(f"Check{letter}{lo}")
        output(imports[-1],["Table"+letter],lines)
    for imp in imports:print("import "+imp,file=h)
    print("namespace Seven\nset_option maxRecDepth 12000",file=h)
    print(f"theorem ok{f} : Part f{f} {name} {k} 0 {k} := {joined(chunks)}",file=h)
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


if __name__=="__main__":
    for f,profile in zip("bcd",profiles,strict=True):
        arr=search(*profile,f)
        scores=set()
        for z,v in histories(*profile,f.upper()):
            scores.add(dict(b=z,c=z+2*(4-v),d=4-v)[f])
        assert arr[-1][1]==sum(1<<v for v in scores)
        print(f,len(arr),"states, independently checked scores",sorted(scores))
        with open("Face"+f.upper()+".lean","w") as h:
            emit(h,f,arr)
            print("end Seven",file=h)
