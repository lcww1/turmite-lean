import Indexing
namespace Sweeper.Memory
set_option maxRecDepth 100000

def upStart (n : Nat) := S n + lead (n%3) + 20*n + 216

theorem coreSplit {n i : Nat} {x z : Int} (hi : i < clockQ (n%3) n)
    (hz : 1 ≤ z) (hu : z < 2*n)
    (pos : atSite prepared (S n+i) = point n x z) :
    (∃ j r e, j<n ∧ r<20 ∧ dropTile[r]?=some e ∧ e.x=x ∧ e.z+2*j=z ∧
      i=lead (n%3)+20*j+r ∧ colour prepared (S n+i)=e.c) ∨
    (∃ j r e, j<n ∧ r<4 ∧ riseTile[r]?=some e ∧ e.x=x ∧ e.z+2*j=z ∧
      i=lead (n%3)+20*n+216+4*(n-1-j)+r ∧ colour prepared (S n+i)=e.c) := by
  have fixed {e} (v : Realises n i e) : e.x=x ∧ e.z=z := by
    have h := v.1.symm.trans pos
    simp only [point,Prod.mk.injEq] at h
    omega
  let a := lead (n%3)
  by_cases h : i < a ∨ a+20*n+216+4*n ≤ i
  · obtain ⟨e,f,m⟩ := upperIndex (n:=n) (q:=n%3) (by omega) h hi
    have := (fixed (actual hi f)).2
    omega
  by_cases l : i < a+20*n
  · let j := (i-a)/20
    let r := (i-a)%20
    have hj : j<n := by unfold j;omega
    have hr : r<20 := by unfold r;omega
    have index : i=a+20*j+r := by unfold j r;omega
    have sub : r<dropTile.length := hr
    have k := List.getElem?_eq_getElem sub
    have v := realDown hj hr k
    rw [← index] at v
    obtain ⟨ex,ez⟩ := fixed v
    exact .inl ⟨j,r,_,hj,hr,k,ex,ez,index,v.2⟩
  by_cases b : i < a+20*n+216
  · obtain ⟨e,f,m⟩ := lowerIndex (n:=n) (q:=n%3) (by omega) (by unfold a at *;omega) b
    have := (fixed (actual hi f)).2
    omega
  let v := i-(a+20*n+216)
  let j := n-1-v/4
  let r := v%4
  have hj : j<n := by unfold j v;omega
  have hr : r<4 := by unfold r;omega
  have index : i=a+20*n+216+4*(n-1-j)+r := by unfold j r v;omega
  have sub : r<riseTile.length := hr
  have k := List.getElem?_eq_getElem sub
  have w := realUp hj hr k
  rw [← index] at w
  obtain ⟨ex,ez⟩ := fixed w
  exact .inr ⟨j,r,_,hj,hr,k,ex,ez,index,w.2⟩

theorem dropBand {r : Nat} {e : Event} (_hr : r<20) (he : dropTile[r]?=some e) :
    -2 ≤ e.x ∧ e.x ≤ 1 ∧ 0 ≤ e.z ∧ e.z ≤ 2 := by
  have check : dropTile.all (fun u => decide (-2 ≤ u.x ∧ u.x ≤ 1 ∧ 0 ≤ u.z ∧ u.z ≤ 2)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check e (List.mem_of_getElem? he))

theorem upBand {r : Nat} {e : Event} (hr : r<4) (he : riseTile[r]?=some e) :
    1 ≤ e.x ∧ e.x ≤ 2 ∧ 0 ≤ e.z ∧ e.z ≤ 1 ∧
      (e.x=2 → (r=1 ∧ e.z=1 ∨ r=2 ∧ e.z=0) ∧ e.c=4) := by
  rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl|rfl <;>
    simp [riseTile] at he <;> subst e <;> decide

theorem coreBand {n t : Nat} {x z : Int} (l : S n ≤ t) (u : t < S (n+1))
    (hz : 1≤z) (hu : z<2*n) (p : atSite prepared t = point n x z) :
    -2 ≤ x ∧ x ≤ 2 ∧ (upStart n ≤ t → 1≤x) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Sstep] at u
  rcases coreSplit (by omega) hz hu p with ⟨j,r,e,_,hr,h,ex,_,eq,_⟩|⟨j,r,e,_,hr,h,ex,_,eq,_⟩
  · have := dropBand hr h
    unfold upStart;omega
  · have := upBand hr h
    omega

def tick2 (n : Nat) (z : Int) :=
  upStart n + 4*(n-1-z.toNat/2) + (2-z.toNat%2)

theorem only2 {n t : Nat} {z : Int} (l : S n ≤ t) (u : t < S (n+1))
    (hz : 1≤z) (hu : z<2*n) (p : atSite prepared t = point n 2 z) :
    t=tick2 n z := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Sstep] at u
  rcases coreSplit (by omega) hz hu p with ⟨j,r,e,_,hr,h,ex,_,eq,_⟩|⟨j,r,e,_,hr,h,ex,ez,eq,_⟩
  · have := dropBand hr h;omega
  · have := (upBand hr h).2.2.2.2 ex
    unfold tick2 upStart;omega

theorem at2 {n : Nat} {z : Int} (hz : 1≤z) (hu : z<2*n) :
    upStart n ≤ tick2 n z ∧ tick2 n z < S (n+1) ∧
    atSite prepared (tick2 n z) = point n 2 z ∧ colour prepared (tick2 n z)=4 := by
  let j := z.toNat/2
  have hj : j<n := by unfold j;omega
  have u : tick2 n z < S (n+1) := by
    rw [Sstep,total _ _ (by omega)]
    unfold tick2 upStart;omega
  refine ⟨by unfold tick2;omega,u,?_⟩
  by_cases b : z.toNat%2=1
  · have v := realUp (r:=1) (v:=⟨2,1,4⟩) hj (by decide) rfl
    rw [show tick2 n z = S n+(lead (n%3)+20*n+216+4*(n-1-j)+1) by unfold tick2 upStart j;omega]
    have eq : liftY (2*j) ⟨2,1,4⟩ = ⟨2,z,4⟩ := by simp [liftY];unfold j;omega
    rw [eq] at v
    exact v
  · have v := realUp (r:=2) (v:=⟨2,0,4⟩) hj (by decide) rfl
    rw [show tick2 n z = S n+(lead (n%3)+20*n+216+4*(n-1-j)+2) by unfold tick2 upStart j;omega]
    have eq : liftY (2*j) ⟨2,0,4⟩ = ⟨2,z,4⟩ := by simp [liftY];unfold j;omega
    rw [eq] at v
    exact v

theorem witness {n t : Nat} {z : Int} (hn : 2≤n) (l : S n ≤ t) (u : t < S (n+1))
    (hz : 1≤z) (hu : z<2*n) :
    ∃ d x, Live prepared t d ∧ atSite prepared (t+d) = point n x z ∧ (x=2 ∨ x= -1) := by
  have l0 := seedMono hn
  have clock : S 2 = 2064 := by decide +kernel
  by_cases a : t ≤ tick2 n z
  · obtain ⟨_,b,p,c⟩ := at2 (n:=n) hz hu
    have r : t+(tick2 n z-t)=tick2 n z := by omega
    have v : Due prepared t (tick2 n z-t) := by
      unfold Due;rw [r,p]
      exact ⟨by omega,fun j hj h => by have := only2 (by omega) (by omega) hz hu h;omega⟩
    refine ⟨_,2,?_,by rw [r,p],.inl rfl⟩
    obtain ⟨k,h,e⟩ := written seedEnd _ (by omega) v.1
    refine ⟨v,k,?_,e⟩
    by_cases m : k<t
    · exact m
    · rw [r,p] at e
      have := only2 (by omega) (by omega) hz hu e
      omega
  · obtain ⟨start,b,p,c⟩ := at2 (n:=n+1) (z:=z+1) (by omega) (by omega)
    have prev := (at2 (n:=n) hz hu).1
    have same : point (n+1) 2 (z+1) = point n (-1) z := by simp [point];omega
    have r : t+(tick2 (n+1) (z+1)-t)=tick2 (n+1) (z+1) := by unfold upStart at start;omega
    have v : Due prepared t (tick2 (n+1) (z+1)-t) := by
      unfold Due;rw [r,p]
      refine ⟨by omega,?_⟩
      intro j hj h
      by_cases w : t+j < S (n+1)
      · rw [same] at h
        have := (coreBand (by omega) w hz hu h).2.2 (by omega)
        omega
      · have := only2 (by omega) (by omega) (by omega) (by omega) h
        omega
    refine ⟨_,-1,?_,by rw [r,p,same],.inr rfl⟩
    obtain ⟨k,h,e⟩ := written seedEnd _ (by omega) v.1
    refine ⟨v,k,?_,e⟩
    by_cases m : k<t
    · exact m
    · have f := v.2 (k-t) (by omega)
      rw [show t+(k-t)=k by omega] at f
      exact False.elim (f e)

end Sweeper.Memory
#print axioms Sweeper.Memory.witness
