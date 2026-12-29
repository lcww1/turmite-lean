from certify import *
def outerpoints():
    S,*_=data()
    n=S[-1]
    _,X,*_=ledger(set(),n)
    schedules={};req=set()
    for k in range(8,11):
        for p in [0,1]:
            q=p+1;L=X[k,p];L.append([n+1]+[0]*6)
            i=0;W=[]
            while L[i][0]<=n:
                a=L[i][0];m=L[i][4:6]
                def valid(v):
                    return v[0]<=n and any(q*v[o+1]<=m[o] for o in range(2))
                j=i
                while j+1<len(L) and valid(L[j]):j+=1
                assert j>i,(k,p,L[i])
                b=L[j][0]-1;w=1 if L[j-1][1]*q<=m[0] else 2
                W.append((a,b,w));req.update((a,b))
                i=j
            schedules[k,p]=W
    print('outer segments',sum(map(len,schedules.values())),len(req-set(S)),'extra snapshots')
    return S,schedules,sorted(req-set(S))

def build():
 S,M,miss=outerpoints()
 rec,*_=ledger(set(miss),S[-1])
 group=[];dep='Step049';n=0;cost=0;s=header(dep)
 for t in miss:
    src=max(a for a in S+miss if a<t)
    s+=emit(src,t,rec[t]);cost+=t-src
    if t==miss[-1] or cost>=2500:
        n+=1;name='Extra'+str(n)
        (base/(name+'.lean')).write_text(s+finish())
        group.append(name);dep=name;s=header(dep);cost=0
 s=header(dep+'\nimport FrontierCases')
 for (k,p),W in M.items():
    s+=f'theorem beyond{k}x{p} (t : ℕ) (lim : t ≤ {S[-1]}) : ¬ Gap {k-1} {p} t := by\n  intro h\n'
    for a,b,w in W:
        if b==S[-1]:
            s+=f'  exact h.{w} (enough (a:={a}) (by omega) lim at{a} at{b} (by decide +kernel))\n'
        else:
            s+=f'  by_cases m{b} : t ≤ {b}\n  · exact h.{w} (enough (a:={a}) (by omega) m{b} at{a} at{b} (by decide +kernel))\n'
    s+='\n'
 s+=f"""theorem face_ceiling (i : ℕ) (l : i ≤ {S[-1]}) : row i ≤ 11 := by
  have e : (activations 1 10 {S[-1]}).card = 0 := by
    rw [demand_eq,at{S[-1]}]
    decide +kernel
  exact (empty_iff _ _).mp e i l

theorem absent {{d p t : ℕ}} (a : 10 ≤ d) (lim : t ≤ {S[-1]}) : ¬ Gap d p t := by
  have m : (activations 1 (d+p) t).card = 0 := by
    apply (empty_iff _ _).mpr
    intro i h
    have := face_ceiling i (h.trans lim)
    omega
  intro h
  apply h.1
  simp [OK,PaidBand,m]

"""
 for p in (0,1):
    s+=f"""theorem outside{p} (t : ℕ) (lim : t ≤ {S[-1]}) (d : ℕ) (hd : 7 ≤ d) : ¬ Gap d {p} t := by
  by_cases a : 10 ≤ d
  · exact absent a lim
  interval_cases d
"""
    for k in range(8,11):s+=f'  · exact beyond{k}x{p} t lim\n'
    s+='\n'
 (base/'Prefix.lean').write_text(s+finish())
 group.append('Prefix')
 (base/'extra').write_text('\n'.join(group)+'\n')
if __name__=='__main__':build()
