from functools import cache


profiles = [
    ((11,11,16,11),(8,7,8,7)),
    ((16,16,11,16),(8,9,8,9)),
    ((11,16,16,16),(8,7,8,7))
]

def histories(n, e, face):
    @cache
    def go(t, d):
        if t == n:
            return {0} if d == e else set()
        for j in range(4):
            k = t[j]
            left = sum("LRRRL"[a % 5] == "L" for a in range(k, n[j]))
            x, y = e[j - 1] - d[j - 1], e[j] - d[j]
            if not abs(x - y) <= left <= min(x + y, 2 * (n[j] - k) - x - y):
                return set()
        out = set()
        for j in range(4):
            a, b = list(t), list(d)
            z = 0
            inside = False
            while a[j] < n[j]:
                k = a[j]
                a[j] += 1
                if (face,j) in [('B',2),('C',0)]:
                    if inside and k in (1,2,3):
                        z += 1
                    if inside and k in (4,9):
                        z += 2
                if face in "CD" and j in (1,3) and inside and k in (4,9):
                    z += 16
                inside ^= "LRRRL"[k % 5] == "L"
                if not inside:
                    out.update(z + u for u in go(tuple(a), tuple(b)))
                    break
                b[j] += 1
                if b[j] > e[j]:
                    break
                j = (j + 1) % 4
        return out

    W = go((0,) * 4, (0,) * 4)
    go.cache_clear()
    return sorted((u%16,u//16) for u in W)

def check():
    B,C,D=[histories(*f,j) for f,j in zip(profiles,'BCD')]
    print('B (Z,S)',B,'C',C,'D',D)
    assert B and C and D
    assert max(z for z,s in B)==1
    assert max(z+2*s for z,s in C)==7
    assert max(s for z,s in D)==3
    assert all(b+c<7 for b,_ in B for c,s in C for _,t in D if s+t==4)
    print("Z(B) + Z(C) at most 6, need 7.")
if __name__=='__main__':check()
