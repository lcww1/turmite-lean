import Cut
import Moving

/-! Necessary past histories at successive entrances. All clocks are
departure clocks. The supply arguments work for any word. -/
namespace TurmiteLean.Highways.Radius
open Memory Short

variable {w : Word} {s : State} {r N a b c i j : Nat} {z : Cell}

def Reused (w : Word) (s : State) (b : Nat) (z : Cell) : Prop :=
  ink w s b z ≠ 0 ∧ ∃ j, b≤j ∧ pos w s j=z

theorem reuse_iff :
    Reused w s b z ↔ (trim w s b).symbols z ≠ 0 := by
  simp only [trim, Reused]
  split <;> grind

/-- The first future departure reads the actual entry colour. -/
theorem Reused.first (h : Reused w s b z) :
    ∃ j, b≤j ∧ pos w s j=z ∧ old w s j = ink w s b z ∧
      ∀ i, b≤i → i<j → pos w s i≠z := by
  obtain ⟨j,⟨le,e⟩,least⟩ := exists_least_nat _ h.2
  have skip : ∀ i, b≤i → i<j → pos w s i≠z :=
    fun i l u k => least _ u ⟨l,k⟩
  refine ⟨j,le,e,?_,skip⟩
  change ink w s j (pos w s j)=_
  rw [e,untouched le skip]

/-- The queried entry colours are supported on a set of diameter at most r.
An arbitrary ready rectangle by itself need not have that property. -/
theorem reuse_pair {u : Cell} (q : Quiet w s r N) (lo : N≤b)
    (h : Reused w s b z) (k : Reused w s b u) : gap z u ≤ r := by
  obtain ⟨j,hj,ej,rj,sj⟩ := h.first
  obtain ⟨i,hi,ei,ri,si⟩ := k.first
  by_cases order : j≤i
  · rw [← ej,← ei]
    exact q j i (by omega) order (ri.symm ▸ k.1)
      (fun t l m => by rw [ei]; exact si t (by omega) m)
  · have d := q i j (by omega) (by omega) (show old w s j ≠ 0 by rw [rj];exact h.1)
      (fun t l m => by rw [ej]; exact sj t (by omega) m)
    rw [ei,ej] at d
    unfold gap at *
    omega

/-- A site outside the earlier square must be supplied again. Its first
read after a is zero, and the last write before b survives to the next
read. No assumption of an actually erased tape is required. -/
theorem resupply (q : Quiet w s r N) (lo : N≤a) (lt : a<b)
    (h : Reused w s b z) (far : r < gap (pos w s a) z) :
    ∃ f v j, a<f ∧ f≤v ∧ v<b ∧ b≤j ∧
      pos w s f=z ∧ old w s f=0 ∧ pos w s v=z ∧ pos w s j=z ∧ old w s j≠0 ∧
      (∀ k, v<k → k<j → pos w s k≠z) ∧ retained r (pos w s) v j := by
  obtain ⟨j,le,ej,rj,skip⟩ := h.first
  have nz : old w s j≠0 := by rw [rj]; exact h.1
  obtain ⟨f,⟨hf,ef⟩,start⟩ := exists_least_nat (fun t => a≤t ∧ pos w s t=z)
    ⟨j,by omega,ej⟩
  have zero : old w s f=0 := by
    apply Classical.byContradiction
    intro bad
    have k := q a f lo hf bad (fun i l u e => start i u ⟨l,e.trans ef⟩)
    rw [ef] at k
    omega
  have bf : f<b := by
    by_cases m : f<j
    · exact Nat.lt_of_not_ge (fun u => skip f u m ef)
    have e : f=j := by
      have := Nat.le_of_not_gt (fun l => start j l ⟨by omega,ej⟩)
      omega
    exact False.elim (nz (e ▸ zero))
  have early : a<f := by
    by_cases e : a=f
    · rw [e,ef] at far
      simp [gap] at far
    omega
  obtain ⟨n,⟨v,eq,hv,mv,ev⟩,last⟩ := exists_least_nat
    (fun n => ∃ v, b-v=n ∧ f≤v ∧ v<b ∧ pos w s v=z)
    ⟨b-f,f,rfl,Nat.le_refl _,bf,ef⟩
  have none : ∀ k, v<k → k<j → pos w s k≠z := by
    intro k u m e
    by_cases hkb : k<b
    · exact last (b-k) (by omega) ⟨k,rfl,by omega,hkb,e⟩
    exact skip k (by omega) m e
  refine ⟨f,v,j,early,hv,mv,le,ef,zero,ev,ej,nz,none,?_⟩
  exact quiet_retains q (by omega) (by omega) (ev.trans ej.symm) nz
    (fun k l t => by rw [ej]; exact none k l t)

/-- The crossing of level h goes from clock a to clock a+1. -/
structure FinalCross (w : Word) (s : State) (d : Side) (h : Int) (a : Nat) : Prop where
  heading : dir w s (a+1)=d
  nearSide : axis d (pos w s a)=h-1
  farSide : axis d (pos w s (a+1))=h
  stays : ∀ j, a<j → h≤axis d (pos w s j)

variable {d : Side} {h k : Int}

theorem FinalCross.ordered (u : FinalCross w s d h a) (v : FinalCross w s d k b)
    (lt : h<k) : a<b := by
  by_cases e : a=b
  · have p := u.nearSide
    rw [e,v.nearSide] at p
    omega
  exact Nat.lt_of_not_ge fun ge => by
    have p := v.stays a (by omega)
    rw [u.nearSide] at p
    omega

/-- Every sufficiently high level admits a last entrance. -/
theorem crossings {p : Nat} {v : Cell} (tr : Translates w s N p v) (hp : 0<p)
    (up : 0<axis d v) (M : Nat) :
    ∃ K : Int, ∀ k, K≤k → ∃ a, M≤a ∧ FinalCross w s d k a := by
  let b := N+M
  refine ⟨axis d (pos w s b)+1,?_⟩
  intro k hk
  obtain ⟨T,gt⟩ := growing tr hp d up b (by unfold b;omega)
    ((k-axis d (pos w s b)).toNat+p)
  let P := fun t => b≤t ∧ ∀ u, t≤u → k≤axis d (pos w s u)
  have ex : ∃ t, P t := by
    refine ⟨b+T, by omega,fun u l => ?_⟩
    have := gt u (by omega)
    omega
  obtain ⟨_|a,⟨g,hg⟩,first⟩ := exists_least_nat P ex
  · have := hg b (by omega)
    omega
  have le : b≤a := by
    have lt : b≠a+1 := by
      intro e
      have := hg b (by omega)
      omega
    omega
  have prev : axis d (pos w s a)<k := by
    apply Int.lt_of_not_ge
    intro ge
    apply first a (by omega)
    refine ⟨le,fun u hu => ?_⟩
    by_cases eq : a=u
    · exact eq ▸ ge
    exact hg u (by omega)
  have next := hg (a+1) (by omega)
  have cross : dir w s (a+1)=d ∧ axis d (pos w s a)=k-1 ∧
      axis d (pos w s (a+1))=k := by
    rw [next_pos] at next ⊢
    generalize dir w s (a+1)=e at next ⊢
    cases d <;> cases e <;> simp only [axis,neighbour] at prev next ⊢ <;> simp <;> omega
  exact ⟨a,by unfold b at le;omega,cross.1,cross.2.1,cross.2.2,fun _ m => hg _ m⟩

theorem along (d : Side) (x y : Cell) :
    axis d y - axis d x ≤ gap x y := by
  unfold gap
  cases d <;> simp only [axis] <;> omega

/-- A deep reuse imposes a lower and upper fence on its supply interval.
In particular, a departure at an earlier cut cannot just be postulated. -/
theorem supply_fence (q : Quiet w s r N) (u : FinalCross w s d h a)
    (v : FinalCross w s d k b) (lo : N≤a) (lt : h<k)
    (read : Reused w s (b+1) z) (front : k≤axis d z) (wide : h+r≤axis d z) :
    ∃ f m j, a<f ∧ f≤m ∧ m<b ∧ b<j ∧
      pos w s f=z ∧ old w s f=0 ∧ pos w s m=z ∧ pos w s j=z ∧
      old w s j ≠ 0 ∧ retained r (pos w s) m j ∧
      (∀ H c, FinalCross w s d H c → axis d z < H → j<c+1) := by
  have le := u.ordered v lt
  have far : r < gap (pos w s a) z := by
    have x := along d (pos w s a) z
    rw [u.nearSide] at x
    omega
  obtain ⟨f,m,j,hf,lm,mb,bj,ef,zero,em,ej,nz,_,keep⟩ :=
    resupply q lo (by omega : a<b+1) read far
  have ne : m≠b := by
    intro eq
    rw [eq] at em
    rw [←em,v.nearSide] at front
    omega
  refine ⟨f,m,j,hf,lm,by omega,bj,ef,zero,em,ej,nz,keep,?_⟩
  intro H c nc lt
  apply Nat.lt_of_not_ge
  intro e
  have x := nc.stays j e
  rw [ej] at x
  omega

/-- Each advancing pair of levels needs a large excursion on at least
one of the two intervening intervals if the last crossing reuses a site
at offset r−2 or deeper. -/
theorem two_intervals (q : Quiet w s r N) (lo : N≤a)
    (u : FinalCross w s d (h-2) a) (v : FinalCross w s d (h-1) b)
    (t : FinalCross w s d h c) (hr : 2≤r)
    (read : Reused w s (c+1) z) (deep : h+r-2 ≤ axis d z) :
    (∃ i, a<i ∧ i<b ∧ axis d (pos w s i) ≥ (h-2)+r ∧ old w s i=0) ∨
    (∃ i, b<i ∧ i<c ∧ axis d (pos w s i) ≥ (h-1)+r-1 ∧ old w s i=0) := by
  obtain ⟨i,m,_,l,im,mc,_,e,zero,_⟩ :=
    supply_fence q u t lo (by omega) read (by omega) (by omega)
  by_cases le : i<b
  · exact .inl ⟨i,l,le,by rw [e];omega,zero⟩
  have ne : i≠b := by
    intro p
    rw [p] at e
    rw [← e,v.nearSide] at deep
    omega
  exact .inr ⟨i,by omega,by omega,by rw [e];omega,zero⟩

/-- A finite quiet window with the last arrival excluded from the reads. -/
def Window (w : Word) (s : State) (r a b : Nat) : Prop :=
  ∀ i j, a ≤ i → i ≤ j → j < b → old w s j ≠ 0 →
    (∀ t, i≤t → t<j → pos w s t ≠ pos w s j) →
    gap (pos w s i) (pos w s j) ≤ r

/-- Clock j reads a nonzero after an excursion of exactly r, with the
preceding departure at or after N. -/
def ExactRead (w : Word) (s : State) (N r j : Nat) : Prop :=
  ∃ m i, N≤m ∧ m<i ∧ i<j ∧ pos w s m=pos w s j ∧ old w s j≠0 ∧
    (∀ t, m<t → t<j → pos w s t ≠ pos w s j) ∧
    (∀ t, m<t → t<j → gap (pos w s t) (pos w s j) ≤ r) ∧
    gap (pos w s i) (pos w s j) = r

theorem window_exact (q : Quiet w s (r+1) N) (lo : N≤a)
    (entry : FinalCross w s d h a)
    (clean : ∀ p, h≤axis d p → ink w s N p=0)
    (fails : ¬Window w s r a b) :
    ∃ j, a<j ∧ j<b ∧ ExactRead w s N (r+1) j := by
  have ex : ∃ i j, a≤i ∧ i≤j ∧ j<b ∧ old w s j≠0 ∧
      (∀ t, i≤t → t<j → pos w s t ≠ pos w s j) ∧
      r<gap (pos w s i) (pos w s j) := by
    apply Classical.byContradiction
    intro bad
    apply fails
    exact fun i j l u f nz skip => Nat.le_of_not_gt (fun g =>
      bad ⟨i,j,l,u,f,nz,skip,g⟩)
  obtain ⟨i,j,l,u,f,nz,skip,g⟩ := ex
  have lt : i<j := by
    by_cases same : i=j
    · simp [same,gap] at g
    omega
  have zero := clean _ (entry.stays j (by omega))
  have hit : ∃ m, N≤m ∧ m<j ∧ pos w s m=pos w s j := by
    apply Classical.byContradiction
    intro bad
    apply nz
    change ink w s j (pos w s j)=0
    rw [untouched (show N≤j by omega) (fun t ht hu e => bad ⟨t,ht,hu,e⟩)]
    exact zero
  obtain ⟨m,hm,mj,em⟩ := hit
  obtain ⟨k,⟨v,hk,hv,vj,ev⟩,last⟩ := exists_least_nat
    (fun k => ∃ v, j-v=k ∧ N≤v ∧ v<j ∧ pos w s v=pos w s j)
    ⟨j-m,m,rfl,hm,mj,em⟩
  have none : ∀ t, v<t → t<j → pos w s t ≠ pos w s j :=
    fun t a b e => last (j-t) (by omega) ⟨t,rfl,by omega,b,e⟩
  have vi : v<i := Nat.lt_of_not_ge (fun h => skip v h vj ev)
  have bound : ∀ t, v<t → t<j → gap (pos w s t) (pos w s j) ≤ r+1 :=
    fun t ht hu => q t j (by omega) (by omega) nz (fun n hn hi => none n (by omega) hi)
  exact ⟨j,by omega,f,v,i,hv,vi,lt,ev,nz,none,bound,Nat.le_antisymm (bound i vi lt) g⟩

/-- Compose two finite tests. The first bounds penetration during a
smaller-radius window. The second requires reuse at a specified offset
from the later crossing. The input tests remain explicit hypotheses. -/
theorem overlap (q : Quiet w s (r+1) N) (lo : N≤a)
    (entry : FinalCross w s d h a) (later : FinalCross w s d k b)
    (lt : h<k) (clean : ∀ p, h≤axis d p → ink w s N p=0)
    {D : Nat} (large : r<D)
    (penetration : ∀ u, a<u → Window w s r a u → axis d (pos w s u)<h+D)
    (read : Reused w s (b+1) z) (front : k≤axis d z) (reach : h+D≤axis d z) :
    ∃ j, a<j ∧ j<b+1 ∧ ExactRead w s N (r+1) j := by
  obtain ⟨f,m,_,l,fm,mb,_,e,_⟩ :=
    supply_fence q entry later lo lt read front (by omega)
  have fail : ¬Window w s r a f := by
    intro good
    have low := penetration f l good
    rw [e] at low
    omega
  obtain ⟨j,u,v,exactRead⟩ := window_exact q lo entry clean fail
  exact ⟨j,u,by omega,exactRead⟩

theorem eleven (q : Quiet LRL s 7 N) (lo : N≤a)
    (entry : FinalCross LRL s d h a) (later : FinalCross LRL s d (h+11) b)
    (clean : ∀ p, h≤axis d p → ink LRL s N p=0)
    (depth : ∀ u, a<u → Window LRL s 6 a u → axis d (pos LRL s u)<h+16)
    (supply : ∃ z, Reused LRL s (b+1) z ∧ (h+11)+5≤axis d z) :
    ∃ j, a<j ∧ j<b+1 ∧ ExactRead LRL s N 7 j := by
  obtain ⟨z,reused,wide⟩ := supply
  exact overlap (r:=6) (D:=16) q lo entry later (by omega) clean (by decide)
    depth reused (by omega) (by omega)

end TurmiteLean.Highways.Radius
