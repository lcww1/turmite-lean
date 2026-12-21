import Entrance
namespace Sweeper.Memory
set_option maxRecDepth 200000
def capPos (n i : Nat) := i < lead (n%3) ∨ lead (n%3)+20*n+216+4*n ≤ i
def Cap (t : Nat) := ∃ n i, t=S n+i ∧ i<clockQ (n%3) n ∧ capPos n i
def dxAt (n t : Nat) := (runP t prepared).x + 3*n
def depthAt (n t : Nat) := (runP t prepared).y - 29 + n
def geometry (n t : Nat) := -2 ≤ dxAt n t ∧ dxAt n t ≤ 18 ∧
    -31 ≤ depthAt n t ∧ depthAt n t ≤ 2*n+19
def inside (n t : Nat) := dxAt n t ≤ 2 ∧ 0 ≤ depthAt n t
def bandCheck (q : Nat) := (opening q).all (fun e => decide
    (-2≤e.x ∧ e.x≤18 ∧ -31≤e.z ∧ e.z≤0)) &&
  (closing q).all (fun e => decide (-2≤e.x ∧ e.x≤18 ∧ -31≤e.z ∧ e.z<0)) &&
  (bottomWord q).all (fun e => decide (-2≤e.x ∧ e.x≤2 ∧ 0≤e.z ∧ e.z≤19))

theorem bandOK (q : Nat) (h : q<3) : bandCheck q := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem coord {n i : Nat} {v : Event} (h : Realises n i v) :
    dxAt n (S n+i)=v.x ∧ depthAt n (S n+i)=v.z := by
  have p:=h.1
  simp only [point,atSite,Prod.mk.injEq] at p
  unfold dxAt depthAt;omega

theorem endInfo {n i : Nat} (b : i<clockQ (n%3) n) (h : capPos n i) :
    geometry n (S n+i) ∧ (depthAt n (S n+i)<0 ∨
      (depthAt n (S n+i) = 0 ∧ i<lead (n%3))) := by
  have hq : n%3<3 := by omega
  have a := bandOK _ hq
  simp only [bandCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at a
  unfold geometry
  rcases h with h|h
  · have hh : i < (opening (n%3)).length := by rw [ol _ hq];omega
    have j := a.1.1 _ (List.getElem_mem hh)
    have w : (schedule (n%3) n)[i]? = some ((opening (n%3))[i]'hh) := by
      rw [beforeBottom _ _ hq (by omega),first _ _ hh];exact List.getElem?_eq_getElem hh
    have := coord (actual b w)
    omega
  · let c := lead (n%3)+20*n+216+4*n
    have hh : i-c < (closing (n%3)).length := by
      rw [cl _ hq];rw [total _ _ hq] at b;unfold c;omega
    have j := a.1.2 _ (List.getElem_mem hh)
    have w : (schedule (n%3) n)[i]? = some ((closing (n%3))[i-c]'hh) := by
      unfold schedule
      rw [later _ _ (by simp only [List.length_append,ol _ hq,dl,ul,rl,bl _ hq];omega)]
      simp only [List.length_append,ol _ hq,dl,ul,rl,bl _ hq]
      exact List.getElem?_eq_getElem hh
    have := coord (actual b w)
    omega

theorem midInfo {n i : Nat} (h : ¬capPos n i) :
    geometry n (S n+i) ∧ inside n (S n+i) := by
  have hq : n%3<3 := by omega
  unfold capPos at h
  unfold geometry inside
  let a:=lead (n%3)
  by_cases d : i<a+20*n
  · let j := (i-a)/20
    let r := (i-a)%20
    have hj : j<n := by unfold j a at *;omega
    have hr : r<20 := by unfold r;omega
    have index : i=a+20*j+r := by unfold j r a at *;omega
    have k:=List.getElem?_eq_getElem (show r<dropTile.length from hr)
    have y:=dropBand hr k
    have x:=coord (realDown hj hr k)
    rw [←index] at x
    simp only [liftY] at x
    omega
  by_cases d' : i<a+20*n+216
  · have a1 := bandOK _ hq
    simp only [bandCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at a1
    have hh : i-(a+20*n)<(bottomWord (n%3)).length := by rw [bl _ hq];omega
    have j:=a1.2 _ (List.getElem_mem hh)
    have w : (schedule (n%3) n)[i]? = some (liftY (2*n) ((bottomWord (n%3))[i-(a+20*n)]'hh)) := by
      unfold a at *
      unfold schedule
      rw [first _ _ (by simp only [List.length_append,ol _ hq,dl,ul,rl,bl _ hq];omega),
        first _ _ (by simp only [List.length_append,ol _ hq,dl,rl,bl _ hq];omega),
        later _ _ (by simp only [List.length_append,ol _ hq,dl];omega)]
      simp only [List.length_append,ol _ hq,dl,rise,List.getElem?_map,List.getElem?_eq_getElem hh]
      rfl
    have b : i<clockQ (n%3) n := by rw [total _ _ hq];unfold a at d';omega
    have := coord (actual b w)
    simp only [liftY] at this
    omega
  · let v := i-(a+20*n+216)
    let j := n-1-v/4
    let r := v%4
    have hj : j<n := by unfold j v a at *;omega
    have hr : r<4 := by unfold r;omega
    have index : i=a+20*n+216+4*(n-1-j)+r := by unfold j r v a at *;omega
    have k:=List.getElem?_eq_getElem (show r<riseTile.length from hr)
    have y:=upBand hr k
    have x:=coord (realUp hj hr k)
    rw [←index] at x
    simp only [liftY] at x
    omega

theorem byClock {n t : Nat} (l : S n≤t) (u : t<S (n+1)) :
    ∃ i, t=S n+i ∧ i<clockQ (n%3) n := by
  rw [Sstep] at u
  exact ⟨t-S n,by omega,by omega⟩

theorem ordered {i j t u : Nat} (a : S i≤t) (_b : t<S (i+1)) (_c : S j≤u) (d : u<S (j+1))
    (le : t≤u) : i≤j := by
  by_cases k : j+1≤i
  · have := seedMono k;omega
  omega

theorem capAt {n i : Nat} (h : i<clockQ (n%3) n) : Cap (S n+i) ↔ capPos n i := by
  constructor
  · rintro ⟨m,j,r,b,c⟩
    have u := Sstep n
    have v := Sstep m
    have h1 : n≤m := ordered (t:=S n+i) (u:=S m+j) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2 : m≤n := ordered (t:=S m+j) (u:=S n+i) (by omega) (by omega) (by omega) (by omega) (by omega)
    have eq : n=m := by omega
    subst m
    rw [show i=j by omega];exact c
  · exact fun k => ⟨_,_,rfl,h,k⟩

theorem earlierCap {a b : Nat} (h : Cap b) (lt : a<b)
    (same : atSite prepared a=atSite prepared b) : Cap a := by
  obtain ⟨n,l,u⟩ := seedBracket a
  obtain ⟨i,rfl,i0⟩ := byClock l u
  obtain ⟨m,j,rfl,j0,c⟩ := h
  have step:=Sstep m
  have a:=ordered l u (j:=m) (u:=S m+j) (by omega) (by omega) (by omega)
  rw [capAt i0]
  apply Classical.byContradiction;intro notCap
  have e := (endInfo j0 c).2
  have f := (midInfo notCap).2.2
  have y := congrArg Prod.snd same
  simp only [atSite] at y
  unfold depthAt at e f
  have eq : n=m := by omega
  subst m
  unfold capPos at notCap
  omega

theorem geo {n t : Nat} (l : S n≤t) (u : t<S (n+1)) : geometry n t := by
  obtain ⟨i,rfl,h⟩ := byClock l u
  by_cases a : capPos n i
  · exact (endInfo h a).1
  · exact (midInfo a).1

theorem shortWhenMid {i j a b : Nat} (l : S i≤a) (u : a<S (i+1))
    (l' : S j≤b) (u' : b<S (j+1)) (e : a<b)
    (same : atSite prepared a=atSite prepared b) (m : ¬Cap b) :
    b-a ≤ 48*i+1709 := by
  obtain ⟨v,rfl,h⟩ := byClock l' u'
  have f := mt (capAt h).mpr m
  have ah := (geo l u).1
  have bh := (midInfo f).2.1
  have x := congrArg Prod.fst same
  simp only [atSite] at x
  unfold dxAt at ah bh
  have ne : j≤i+1 := by omega
  have step := seedMono ne
  have m0 := (seedCap i).2
  have bound : lead (j%3) ≤ 387 := by
    rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with w|w|w <;> rw [w] <;> decide
  unfold capPos at f
  omega

theorem longGap {n t a b : Nat} (l : S n≤t) (u : t<S (n+1))
    (ht : a<t) (hb : t≤b) (g : Gap prepared a b) (hg : 48*n+1836 < b-a) :
    S (n-6) ≤ a ∧ b < S (n+7) ∧ Cap b := by
  obtain ⟨i,r,s⟩ := seedBracket a
  obtain ⟨j,v,w⟩ := seedBracket b
  have h1 := ordered r s l u (by omega)
  have h2 := ordered l u v w hb
  have x := congrArg Prod.fst g.2.2.1
  simp only [atSite] at x
  have f := (geo r s).1
  have h := (geo v w).2.1
  unfold dxAt at f h
  have le : j≤i+6 := by omega
  refine ⟨Nat.le_trans (seedMono (by omega)) r,Nat.lt_of_lt_of_le w (seedMono (by omega)),?_⟩
  apply Classical.byContradiction
  intro m
  have := shortWhenMid r s v w g.1 g.2.2.1 m
  omega
end Sweeper.Memory
#print axioms Sweeper.Memory.longGap
