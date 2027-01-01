from functools import cache


profiles = [
    ((11,11,16,11),(7,8,7,8)),
    ((16,16,11,16),(9,8,9,8)),
    ((11,16,16,16),(7,8,7,8))
]

def histories(n, e, face):
    @cache
    def go(t, d):
        if t == n:
            return {0:""} if d == e else {}
        for j in range(4):
            k = t[j]
            left = sum("LRRRL"[a % 5] == "L" for a in range(k, n[j]))
            x, y = e[j - 1] - d[j - 1], e[j] - d[j]
            if not abs(x - y) <= left <= min(x + y, 2 * (n[j] - k) - x - y):
                return {}
        out = {}
        for j in range(4):
            start = j
            a, b = list(t), list(d)
            z = 0
            inside = False
            while a[j] < n[j]:
                k = a[j]
                a[j] += 1
                if inside and (face,j) in [('B',2),('C',0)] and k in (1,2,3,4,5,10):
                    z |= 1 << (1,2,3,4,5,10).index(k)
                if inside and face in "CD" and j in (1,3) and k in (5,10):
                    corner=j if face=="C" else 4-j
                    z |= 1 << (6+(corner-1)+(k==10))
                inside ^= "LRRRL"[k % 5] == "L"
                if not inside:
                    for u,w in go(tuple(a),tuple(b)).items():
                        out.setdefault(u|z,str(start)+w)
                    break
                b[j] += 1
                if b[j] > e[j]:
                    break
                j = (j + 1) % 4
        return out

    W = go((0,) * 4, (0,) * 4)
    go.cache_clear()
    return W

def check():
    B,C,D=[histories(*f,j) for f,j in zip(profiles,'BCD')]
    print('contact patterns',len(B),len(C),len(D))
    W={}
    for a in B:
        for c in C:
            for d in D:
                W.setdefault(1023^a^c^d,(B[a],C[c],D[d]))
    assert 0 not in W
    for i in range(10):print(i,W.get(1<<i))
    return W

def expand(word):
    clock=[0]*4
    events=[]
    for c in word:
        i=int(c)
        inside=False
        while True:
            events.append(i)
            inside ^= clock[i]%5 in (0,4)
            clock[i]+=1
            if not inside:break
            i=(i+1)%4
    return events

def render():
    W=check()
    with open("Examples.lean","w") as h:
        print("import Core\nnamespace Seven",file=h)
        for j,face in enumerate('BCD'):
            entries=[expand(W[1<<i][j]) for i in range(10)]
            print(f"def word{face} : List (List Nat) := {entries}",file=h)
        print("end Seven",file=h)
if __name__=='__main__':render()
