"""Forward closure, one physical visit per step. Visit counters are exact to 6."""
def graph(f):
    caps=(2,2,2,2) if f=='d' else (8,1,0,1) if f=='a' else (5,1,1,1)
    states=[(4,(0,)*4,(0,)*4,0,0)]
    ids={states[0]:0}
    out=[]
    finals=set()
    for m,t,u,d,s in states:
        key=m+8*d+32*s+sum((t[j]+16*u[j])<<(8+8*j) for j in range(4))
        if m==4 and all(k in (6,11) for k in t) and (
             f=='d' or (f=='a' and t[2]==11 and d==1) or (f=='b' and d==3)):
            finals.add(s)
        dest=[0]*4
        for i in range(4) if m==4 else (m,):
            a,b=list(t),list(u)
            left=t[i]%5 in (0,4)
            if m==4 and not left:
                r=0 if f=="a" and i==2 else i
                if u[r]==caps[r]:continue
                b[r]+=1
            a[i]=t[i]+1 if t[i]<11 else 7
            j=(i+1)%4 if left==(m==4) else 4
            x=d
            if left and (f,i) in [('a',2),('b',0)]:
                x=(x+(1 if m==4 else -1))%4
            y=s+int(m!=4 and ((t[i]==0 and f!='a' and i in (1,3)) or
                       (t[i]==4 and (f,i) in [('a',2),('b',0)])))
            v=(j,tuple(a),tuple(b),x,y)
            if v not in ids:
                ids[v]=len(states)
                states.append(v)
            dest[i]=ids[v]
        out.append((key,0,dest))
    assert finals=={int(f!='a')}
    print(f,len(out),finals)
    return out


def emit(h, f, arr):
    def packed(row):
        key, price, d = row
        assert key < 2**40 and price == 0 and max(d) < 65536
        return key + (price << 104) + sum(x << (40 + 16 * i) for i, x in enumerate(d))

    width = 104 + max(p.bit_length() for a, p, d in arr)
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
if __name__=="__main__":
    for name in "abd":
        with open("Face"+name.upper()+".lean","w") as h:
            print("import Core\nnamespace FirstFifth\nset_option maxRecDepth 10400\nset_option maxHeartbeats 16000000", file=h)
            emit(h,name,graph(name))
            print("end FirstFifth", file=h)
