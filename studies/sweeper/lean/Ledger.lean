import Trace
namespace Sweeper.Memory.Affine.Census

def Latest (lo t : Nat) (site : Int × Int) (a : Nat) :=
  lo≤a ∧ a<t ∧ Cap a ∧ atSite prepared a=site ∧
    ∀ k, a<k → k<t → Cap k → atSite prepared k≠site

def EdgeArc (n a b : Nat) (z : Arc) :=
  (S n:Int)+z.l.eval n=(a:Int)+1 ∧ (S n:Int)+z.r.eval n=(b:Int)+1

def Relevant (n a b : Nat) :=
   48*n+1836 < b-a ∧ S n ≤ b ∧ a+1 < S (n+1)

structure Valid (n lo t : Nat) (m : Bank) : Prop where
  sound : ∀ x y, safe x y → ∀ g, get m.mem (key x y)=some g →
    ∃ a, Latest lo t (point n x y) a ∧ (S n:Int)+g.eval n=a
  full : ∀ x y, safe x y → ∀ a, Latest lo t (point n x y) a →
    ∃ g, get m.mem (key x y)=some g ∧ (S n:Int)+g.eval n=a
  valid : ∀ z ∈ m.arcs, ∃ a b, lo≤a ∧ b<t ∧ Gap prepared a b ∧ EdgeArc n a b z
  covers : ∀ a b, lo≤a → b<t → Gap prepared a b → Cap b → Relevant n a b →
    ∃ z ∈ m.arcs, EdgeArc n a b z

theorem latestStep {lo t a : Nat} (site : Int × Int) (l : lo≤t) (h : Cap t) :
    Latest lo (t+1) site a ↔ if site = atSite prepared t then a=t else Latest lo t site a := by
  split
  next s =>
    constructor
    · rintro ⟨_,i,_,_,j⟩
      apply Classical.byContradiction;intro e
      exact j t (by omega) (by omega) h s.symm
    · rintro rfl
      exact ⟨l,by omega,h,s.symm,by intros; omega⟩
  next s =>
    constructor
    · rintro ⟨b,c,d,e,f⟩
      have p : a≠t := by rintro rfl;exact s e.symm
      exact ⟨b,by omega,d,e,fun k i j => f k i (by omega)⟩
    · rintro ⟨b,c,d,e,f⟩
      refine ⟨b,by omega,d,e,?_⟩
      intro k i j p
      by_cases a : k=t
      · subst k;exact Ne.symm s
      · exact f k i (by omega) p

theorem latestGap {lo t a : Nat} (h : Cap t) (c : colour prepared t ≠ 0) :
    Latest lo t (atSite prepared t) a ↔ lo≤a ∧ Gap prepared a t := by
  constructor
  · rintro ⟨l,b,_,i,j⟩
    exact ⟨l,b,c,i,fun k x y eq => j k x y (earlierCap h y eq) eq⟩
  · rintro ⟨l,b,_,i,j⟩
    exact ⟨l,b,earlierCap h b i,i,fun k x y _ => j k x y⟩

theorem base (n lo : Nat) : Valid n lo lo empty := by
  constructor
  · simp [empty,get]
  · intro x y _ a h;unfold Latest at h;omega
  · simp [empty]
  · intro a b ha hb g;have := g.1;omega

theorem quietStep {n lo t u m} (v : Valid n lo t m) (l : t≤u)
    (quiet : ∀ i, t≤i → i<u → ¬Cap i) : Valid n lo u m := by
  have lift (s : Int × Int) (a : Nat) : Latest lo t s a ↔ Latest lo u s a := by
    constructor
    · rintro ⟨b,c,d,e,f⟩
      refine ⟨b,by omega,d,e,?_⟩
      intro k i j p
      have : k<t := by apply Classical.byContradiction;intro r; exact quiet k (by omega) j p
      exact f k i this p
    · rintro ⟨b,c,d,e,f⟩
      have : a<t := by apply Classical.byContradiction;intro r;exact quiet a (by omega) c d
      exact ⟨b,this,d,e,fun k i j => f k i (by omega)⟩
  constructor
  · intro x y h g e
    obtain ⟨a,r,s⟩:=v.sound x y h g e
    exact ⟨a,(lift _ _).mp r,s⟩
  · intro x y h a e;exact v.full x y h a ((lift _ _).mpr e)
  · intro z h
    obtain ⟨a,b,r,s,e,f⟩ := v.valid z h
    exact ⟨a,b,r,by omega,e,f⟩
  · intro a b ha hb g cp r
    exact v.covers a b ha (by apply Classical.byContradiction;intro d; exact quiet b (by omega) hb cp) g cp r

theorem memRec {m : Bank} {e : Mark} {z : Arc} :
    z ∈ (record m e).arcs ↔ z ∈ m.arcs ∨
      ∃ g, get m.mem (key e.x e.z) = some g ∧ e.c≠0 ∧ keep (arc g e.line) ∧ z=arc g e.line := by
  simp only [record,push]
  cases get m.mem (key e.x e.z) with
  | none => simp
  | some g =>
    simp only [Option.some.injEq]
    split
    next h => simp [h.1,h.2,or_comm]
    next h => grind

theorem evalGap (z : Arc) (n : Int) : (gap z).eval n = z.r.eval n-z.l.eval n := by
  simp only [gap,Line.eval,Int.sub_mul];omega

theorem retain {n a b z} (hn : 60≤n) (h : EdgeArc n a b z) (r : Relevant n a b) : keep z := by
  have hn' : (60:Int) ≤ n := by omega
  have upper : clockQ (n%3) n≤24*n+1082 := by
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with a|a|a <;>
      rw [a] <;> simp only [clockQ] <;> omega
  have := Sstep n
  unfold EdgeArc at h
  unfold Relevant at r
  have one : below (gap z) ⟨48,1835⟩ ≠ true := by
    intro e; have le := below_ok hn' e
    rw [evalGap] at le
    change _ ≤ 48*(n:Int)+1835 at le
    omega
  have two : below z.r ⟨0,0⟩ ≠ true := by
    intro e;have le := below_ok hn' e
    change _ ≤ 0*(n:Int)+0 at le
    omega
  have three : below ⟨24,1082⟩ z.l ≠ true := by
    intro e;have le := below_ok hn' e
    change 24*(n:Int)+1082 ≤ _ at le
    omega
  simp [keep,one,two,three]


theorem recordStep {n lo t m e} (hn : 60≤n) (l : lo≤t)
    (v : Valid n lo t m) (rd : reads n t e) : Valid n lo (t+1) (record m e) := by
  obtain ⟨cp,s,pos,col,tm⟩:=rd
  have changeAt (x y : Int) (h : safe x y) :
      get (record m e).mem (key x y) =
        if point n x y=atSite prepared t then some e.line else get m.mem (key x y) := by
    simp only [record,write_read s h,pos]
    have r : point n x y=point n e.x e.z ↔ x=e.x ∧ y=e.z := by
      simp only [point,Prod.mk.injEq];omega
    simp only [r]
  have edge (a : Nat) (g : Line) (h : (S n:Int)+g.eval n=a) : EdgeArc n a t (arc g e.line) := by
    simp only [EdgeArc,arc,plus_eval];omega
  constructor
  · intro x y h g a
    rw [changeAt _ _ h] at a
    simp only [latestStep _ l cp]
    split at a
    next eq =>
      simp only [ite_eq_left eq]
      cases a
      exact ⟨t,rfl,tm⟩
    next eq =>
      simp only [ite_eq_right eq]
      exact v.sound x y h g a
  · intro x y h a b
    rw [latestStep _ l cp] at b
    simp only [changeAt _ _ h]
    split at b
    next eq =>
      simp only [ite_eq_left eq]
      exact ⟨e.line,rfl,b.symm ▸ tm⟩
    next eq =>
      simp only [ite_eq_right eq]
      exact v.full x y h a b
  · intro z hz
    rcases memRec.mp hz with q|⟨g,d,r,_,rfl⟩
    · obtain ⟨a,b,f,j,h,k⟩:=v.valid z q
      exact ⟨a,b,f,by omega,h,k⟩
    · obtain ⟨a,u,w⟩:=v.sound e.x e.z s g d
      rw [←pos,latestGap cp (by rw [col];exact r)] at u
      exact ⟨a,t,u.1,by omega,u.2,edge a g w⟩
  · intro a b ha hb g c r
    by_cases lt : b<t
    · obtain ⟨z,mem,ed⟩:=v.covers a b ha lt g c r
      exact ⟨z,memRec.mpr (.inl mem),ed⟩
    have eq : b=t := by omega
    subst b
    have h := (latestGap cp g.2.1).mpr ⟨ha,g⟩
    rw [pos] at h
    obtain ⟨f,i,u⟩:=v.full e.x e.z s a h
    have ed:=edge a f u
    exact ⟨_,memRec.mpr (.inr ⟨f,i,by rw [←col];exact g.2.1,retain hn ed r,rfl⟩),ed⟩

theorem ledger {n lo t u m w} (hn : 60≤n) (tr : Trace n t u w)
    (l : lo≤t) (v : Valid n lo t m) : Valid n lo u (w.foldl record m) := by
  induction tr generalizing m with
  | quiet lt q => exact quietStep v lt q
  | one r => exact recordStep hn l v r
  | seq a _ i j =>
    rw [List.foldl_append]
    exact j (Nat.le_trans l (increasing a)) (i l v)

theorem captures {n j : Nat} (hn : 60≤n) (hj : j<clockQ (n%3) n) :
    Models [recovered (n%3)] n j (fun g => ∃ d p, Link prepared (S n+j) d p ∧ d+p=g) := by
  have tr := wholeTrace (n:=n) (k:=13) hn (by omega)
  rw [show n-6+13=n+7 by omega] at tr
  have v:=ledger hn tr (Nat.le_refl _) (base n _)
  have step:=Sstep n
  let t := S n+j
  have lt : S n≤t := by unfold t;omega
  have ut : t<S (n+1) := by unfold t;omega
  have included (a : Arc) : member [recovered (n%3)] a ↔ a∈recovered (n%3) := by
    simp [member]
  constructor
  · intro z h act
    obtain ⟨a,b,_,_,g,ed⟩:=v.valid z ((included _).mp h)
    unfold EdgeArc at ed
    unfold active at act
    refine ⟨b-t,t-a,?_,?_⟩
    · rw [link_gap,show S n+j-(t-a)=a by unfold t;omega,show S n+j+(b-t)=b by unfold t;omega]
      unfold t;exact ⟨by omega,by omega,g⟩
    · rw [evalGap];unfold t;omega
  · rintro b ⟨d,p,link,rfl⟩
    by_cases h : ((d+p:Nat):Int) ≤ 48*n+1836
    · exact .inl h
    right
    obtain ⟨l,u,g⟩:=(link_gap _ _ _ _).mp link
    change p≤t at u
    change Gap prepared (t-p) (t+d) at g
    have hi : 48*n+1836<t+d-(t-p) := by omega
    obtain ⟨left,right,cp⟩:=longGap lt ut (by omega) (by omega) g hi
    obtain ⟨z,incl,ed⟩:=v.covers _ _ left right g cp ⟨hi,by omega,by omega⟩
    refine ⟨z,(included _).mpr incl,?_,?_⟩ <;> unfold EdgeArc at ed <;> unfold t at *
    · unfold active; omega
    · rw [evalGap];omega

end Sweeper.Memory.Affine.Census
