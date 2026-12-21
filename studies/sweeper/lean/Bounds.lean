import Rows
namespace Sweeper.Memory

theorem countBounds {n t m : Nat} (hn : 2≤n) (l : S n ≤ t) (u : t < S (n+1))
    (v : Count prepared t m) : 2*n-1 ≤ m ∧ m ≤ S (n+17)-t := by
  obtain ⟨ds,nd,len,mem⟩ := v
  let row := fun d => ((runP (t+d) prepared).y - 30 + (n:Int)).toNat
  have a : List.range (2*n-1) ⊆ ds.map row := by
    intro j hj
    have b := List.mem_range.mp hj
    obtain ⟨d,x,alive,pos,_⟩ := witness (z:=(j:Int)+1) hn l u (by omega) (by omega)
    refine List.mem_map.mpr ⟨d,(mem d).mpr alive,?_⟩
    have r := congrArg Prod.snd pos
    change (runP (t+d) prepared).y = 29-(n:Int)+(j+1) at r
    unfold row
    omega
  have b : ds ⊆ List.range (S (n+17)-t) := by
    intro d hd
    obtain ⟨p,f⟩ := isLive.mp ((mem d).mp hd)
    have := (envelope l u f).2
    exact List.mem_range.mpr (by omega)
  have r := List.nodup_range.length_le_of_subset a
  have s := nd.length_le_of_subset b
  rw [List.length_range,List.length_map] at r
  rw [List.length_range] at s
  omega

theorem peakOf {P : Nat → Prop} {m : Nat} (has : ∃ r, P r)
    (h : ∀ r, P r → r ≤ m) : ∃ r, Peak P r := by
  obtain ⟨a,b⟩ := has
  have sub := h a b
  obtain ⟨i,_,v,p⟩ := closest (P:=P) (t:=m+1) ⟨a,by omega,b⟩
  exact ⟨i,v,fun j hj => by have := h j hj; by_cases g : j ≤ i; exact g; exact False.elim (p j (by omega) (by omega) hj)⟩

theorem speed (s : PSt) (t d : Nat) : dist s t d ≤ d := by
  induction d with
  | zero => simp [dist]
  | succ d ih =>
    let a := runP (t+d) s
    have unit : ((stepP a).x-a.x).natAbs + ((stepP a).y-a.y).natAbs = 1 := by
      let h := (a.h + turn (a.p a.x a.y))%4
      have x : (stepP a).x = a.x+dx h := rfl
      have y : (stepP a).y = a.y+dy h := rfl
      rw [x,y]
      have range : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by unfold h;omega
      rcases range with b|b|b|b <;> rw [b] <;> simp [dx,dy] <;> omega
    have next : runP (t+d.succ) s = stepP a := by rw [show t+d.succ=t+d+1 by omega,runP_add (t+d) 1];rfl
    unfold dist at *
    rw [next]
    change (a.x-(runP t s).x).natAbs+(a.y-(runP t s).y).natAbs ≤ d at ih
    omega

theorem spanGap {s : PSt} {t d p : Nat} (v : Link s t d p) :
    2*dist s t d ≤ d+p := by
  have h := speed s (t-p) p
  have l := speed s t d
  have s0 := v.2.2.1
  have pos := v.2.2.2.1
  simp only [atSite,Prod.mk.injEq] at pos
  unfold dist at *
  rw [show t-p+p=t by omega] at h
  omega

theorem width {n t d p : Nat} (l : S n ≤ t) (u : t < S (n+1))
    (v : Link prepared t d p) : d+p ≤ S (n+17)-S (n-16) := by
  have h := envelope l u v
  have b := v.2.2.1
  omega

theorem peaks {n t : Nat} (hn : 2≤n) (l : S n ≤ t) (u : t < S (n+1)) :
    (∃ r, MaxRadius prepared t r) ∧ (∃ g, MaxGap prepared t g) := by
  obtain ⟨d,_,live,_⟩ := witness (z:=1) hn l u (by omega) (by omega)
  obtain ⟨p,w⟩ := isLive.mp live
  constructor
  · apply peakOf (m:=S (n+17)-S (n-16))
    · exact ⟨_,d,p,w,rfl⟩
    · rintro r ⟨i,j,a,rfl⟩
      have := width l u a
      have := spanGap a
      omega
  · apply peakOf (m:=S (n+17)-S (n-16))
    · exact ⟨_,d,p,w,rfl⟩
    · rintro g ⟨i,j,a,rfl⟩
      exact width l u a

theorem spread {n t r g : Nat} (hn : 2≤n) (l : S n ≤ t) (u : t < S (n+1))
    (rad : MaxRadius prepared t r) (gap : MaxGap prepared t g) :
    n-1 ≤ r ∧ 2*r ≤ g ∧ g ≤ S (n+17)-S (n-16) := by
  have far (z : Int) (a : 1≤z) (b : z<2*n) :
      (29-(n:Int)+z-(runP t prepared).y).natAbs ≤ r := by
    obtain ⟨d,x,live,p,_⟩ := witness hn l u a b
    obtain ⟨age,w⟩ := isLive.mp live
    have k := rad.2 _ ⟨d,age,w,rfl⟩
    unfold dist at k
    simp only [atSite,point,Prod.mk.injEq] at p
    omega
  have f := far 1 (by omega) (by omega)
  have h := far (2*n-1) (by omega) (by omega)
  obtain ⟨i,j,a,e⟩ := rad.1
  have k := gap.2 (i+j) ⟨i,j,a,rfl⟩
  have := spanGap a
  obtain ⟨i,j,b,rfl⟩ := gap.1
  exact ⟨by omega,by omega,width l u b⟩
end Sweeper.Memory
#print axioms Sweeper.Memory.spread
