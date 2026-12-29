from outer import *
def build_cases():
    S,M,extras=outerpoints()
    _,X,C,O,E,H=ledger(set(),142867)
    spec=[(4,0,5336,5539,5340,5359,0,7,327),(6,1,46098,62240,51809,52703,5,9,2952)]
    required={5340,5359,5360,51809,52703,52704,38672}
    heights={r:[(h,b) for h,a,b,w in H if h<j and w==r] for d,p,u,v,lo,hi,m,r,j in spec}
    extraTrips={327,336,2648,2672,2952,3233,3401,3525}
    close={b:(h,w) for h,a,b,w in H if h in extraTrips or any((h,b) in A for A in heights.values())}
    required.update(close)
    short=sorted(required-set(S+extras))
    rec,*_=ledger(set(short),max(short))
    names=[];n=0;dep='AllSeven';s=header(dep+'\nimport TripIdentity');cost=0
    for t in short:
        i=max(k for k in S+extras+short if k<t)
        s+=emit(i,t,rec[t]);cost+=t-i
        if t==short[-1] or cost>=2500:
            n+=1;name='TripStep'+str(n)
            (base/(name+'.lean')).write_text(s+finish())
            dep=name;names.append(dep);s=header(dep);cost=0
    s=header(dep)
    for b,(j,w) in close.items():
        s+=f'theorem close{j} : Closes {b} {j} {w} := certified at{b} (by decide +kernel)\n'
    for d,p,u,v,lo,hi,m,r,j in spec:
        Y=heights[r];values=', '.join(str(h) for h,b in Y)
        s+=f"""
def earlier{r} : Finset ℕ := {{{values}}}
theorem actual{r} : trips 1 {r-1} {lo} = earlier{r} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z a
    simp only [earlier{r},Finset.mem_insert,Finset.mem_singleton] at a
    rcases a with {'|'.join(['rfl']*len(Y))}
"""
        for h,b in Y:s+=f'    · exact carries (b:={b}) (by decide +kernel) close{h}\n'
        s+=f'  · rw [supply_eq,at{lo}]\n    decide +kernel\n\n'
        sv=([u,lo,hi+1,v+1] if p==0 else [u,46590,51792,lo,hi+1,56747,59970,v+1])
        s+=f"""theorem least{r} (t : ℕ) (a : {u} ≤ t) (b : t ≤ {v}) :
    Margin {d} {p} {m} t ∧ (¬ Margin {d} {p} {m+1} t ↔ {lo} ≤ t ∧ t ≤ {hi}) := by
  have outside : t < {lo} ∨ {hi} < t → Margin {d} {p} {m+1} t := by
    intro h
"""
        for x,z in zip(sv,sv[1:]):
            if x==lo:continue
            s+=f'    by_cases y{z} : t < {z}\n    · exact holds (a:={x}) (b:={z-1}) (by omega) (by omega) at{x} at{z-1} (by decide +kernel)\n'
        s+='    omega\n'
        s+=f"""  constructor
  · by_cases h : t < {lo} ∨ {hi} < t
    · have e := outside h
      unfold Margin at *
      omega
    exact holds (a:={lo}) (b:={hi}) (by omega) (by omega) at{lo} at{hi} (by decide +kernel)
  constructor
  · intro h
    have := mt outside h
    omega
  · intro h
    exact tight (a:={lo}) (b:={hi}) h.1 h.2 at{lo} at{hi} (by decide +kernel)

"""
    s+="""
theorem restoreA :
    summary 4 0 5539 = ⟨336,16,19,19,12,18,20⟩ ∧
    summary 4 0 5540 = ⟨337,16,19,19,12,19,21⟩ := by
  rw [inspect_eq at5539,inspect_eq at5540]
  decide +kernel

theorem restoreB :
    summary 6 1 62240 = ⟨3525,24,41,41,45,81,101⟩ ∧
    summary 6 1 62241 = ⟨3526,24,41,41,46,82,102⟩ := by
  rw [inspect_eq at62240,inspect_eq at62241]
  decide +kernel

theorem age_split :
    entries 0 38672 = 2229 ∧
    ((trips 1 8 51809).filter fun j => 2229 < j).card = 6 ∧
    ((trips 1 8 51809).filter fun j => j ≤ 2229).card = 12 := by
  rw [← number,at38672,actual9]
  decide +kernel

"""
    (base/'Rescue.lean').write_text(s+finish());names.append('Rescue')
    (base/'identities').write_text('\n'.join(names)+'\n')
    print(len(short),'new checkpoints and',len(close),'certified trip claims')
if __name__=='__main__':build_cases()
