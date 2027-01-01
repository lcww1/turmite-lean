from functools import cache
profiles=[((11,11,16,11),(9,6,7,8)),((16,16,16,16),(9,8,7,10)),((11,16,16,16),(9,6,7,8)),((16,16,11,16),(9,8,7,10)),((16,16,11,16),(9,6,7,8))]
contacts=[(1,1,2,3),(1,3,2,1),(3,1,4,3),(3,3,4,1),(0,2,1,0),(1,2,4,0),(2,2,3,0)]
weights=[[5, 197, -23, 113, 0, 0, 0, 43, 0, -39], [0, 115, -122, 49, -89, 0, 0, 30, 0, -49], [0, 133, -190, 102, -172, 0, -38, 35, 0, -13], [0, 133, -177, 96, -142, 0, 0, 33, 0, -17], [100, 320, -100, 224, -100, 0, 0, 130, 0, 0], [37, 116, -32, 83, -30, 0, 0, 17, 0, -70], [3, 148, -105, 100, -75, 0, 0, 61, 0, -25]]
def expanded(w):
 return [w[i] for i in [0,7,7,7,1,2,8,8,8,3,4,9,9,9,5,6]]
W=[[[] for i in range(4)] for j in profiles]
for (a,b,c,d),w in zip(contacts,weights):
 W[a][b]=W[c][d]=expanded(w)
def credit(f,i,t,b):
 w=W[ord(f)-97][i]
 v=w[t] if w else 0
 return max(v if b else -v,0)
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
                best = max(best,price + credit(w, i, t, f != 4))
        key = f + sum(x << (4 * k + 4 + k // 5) for k, x in enumerate(s))
        result.append((key, best, succ))
        return len(result) - 1, best

    idx, price = visit(*root)
    print(n, e, q, idx, hex(price), sum(bool(y) for x, y, z in result))
    visit.cache_clear()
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
            print("namespace Five\nset_option maxRecDepth 12000\nset_option maxHeartbeats 20000000",file=stream)
            print(*lines,sep="\n",file=stream)
            print("end Five",file=stream)
    defs.append(f"def {name} (i : Nat) :=\n  let u := i/32\n  let w := {top(pieces)}\n  (w >>> ({width}*(i%32))) % 2^{width}")
    output("Table"+letter,["Core" if f in "abcde" else "Small"],defs)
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
    print("namespace Five\nset_option maxRecDepth 12000",file=h)
    print(f"theorem ok{f} : Part f{f} {name} {k} 0 {k} := {joined(chunks)}",file=h)

    val=arr[-1][1]-1
    print(f"""theorem upper{f} {{h}} (leg : History f{f} f{f}.root h) : score f{f} h ≤ {val} := by
  have u := covered ok{f} leg {k-1} (by decide) (by decide +kernel)
  have e : price ({name} {k-1}) = {val+1} := by decide +kernel
  rw [e] at u
  omega
#print axioms upper{f}
end Five""",file=h)

if __name__=='__main__':
    for f,p,ws in zip("abcde",profiles,W,strict=True):
        arr=search(*p,f)
        offset=sum(max(-x,0) for w in ws for x in w)
        print(f,len(arr),'adjusted',arr[-1][1]-1,'signed',arr[-1][1]-1-offset)
        with open("Face"+f.upper()+".lean","w") as h:emit(h,f,arr)
        del arr
