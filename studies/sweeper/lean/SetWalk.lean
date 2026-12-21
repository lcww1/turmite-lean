import Ends
import Results
namespace Sweeper.Memory.Back
abbrev Site := Int × Int
abbrev Region := Int → Int → Prop
def together (a b : Region) : Region := fun x z => a x z ∨ b x z
infixr:62 " ⊔ₛ " => together
def slab (h : Int) (s : List Site) : Region := fun x z => (x,z-h) ∈ s
def Size (U : Region) (m : Nat) := ∃ s : List Site, s.Nodup ∧ s.length=m ∧ ∀ x z, (x,z)∈s ↔ U x z
def Near (U : Region) (x z : Int) (r : Nat) :=
   (∀ i j, U i j → (i-x).natAbs+(j-z).natAbs ≤ r) ∧
     ∃ i j, U i j ∧ (i-x).natAbs+(j-z).natAbs = r

theorem joinSize {a b : Region} {p q} (l : Size a p) (r : Size b q)
    (d : ∀ x z, a x z → b x z → False) : Size (a ⊔ₛ b) (p+q) := by
  obtain ⟨s,ns,ls,ms⟩:=l
  obtain ⟨t,nt,lt,mt⟩:=r
  refine ⟨s++t,List.nodup_append.mpr ⟨ns,nt,?_⟩,by simp [ls,lt],?_⟩
  · rintro ⟨x,z⟩ a _ b rfl
    exact d x z ((ms x z).mp a) ((mt x z).mp b)
  · simp [together,ms,mt]

theorem slabSize {s : List Site} (h : Int) (nd : s.Nodup) : Size (slab h s) s.length := by
  refine ⟨s.map (fun (p : Site) => (p.1,p.2+h)),?_,List.length_map _,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    rintro ⟨x,y⟩ ⟨a,b⟩ ne h
    simp only [Prod.mk.injEq] at *
    exact ne (by simp only [Prod.mk.injEq];omega)
  · intro x z
    simp only [List.mem_map,slab]
    constructor
    · rintro ⟨⟨a,b⟩,m,e⟩;simp only [Prod.mk.injEq] at e
      rwa [show (x,z-h)=(a,b) by simp only [Prod.mk.injEq];omega]
    · intro r;exact ⟨_,r,by simp⟩

theorem sizeEq {a : Region} {p q} (l : Size a p) (r : Size a q) : p=q := by
  obtain ⟨s,ns,ls,ms⟩:=l
  obtain ⟨t,nt,lt,mt⟩:=r
  have u : s ⊆ t := by rintro ⟨x,z⟩;simp [ms,mt]
  have v : t ⊆ s := by rintro ⟨x,z⟩;simp [ms,mt]
  have := ns.length_le_of_subset u
  have := nt.length_le_of_subset v
  omega

def present (n t : Nat) : Region :=
  fun x z => ∃ d, Live prepared t d ∧ atSite prepared (t+d)=point n x z

theorem boxCount {n t l} (h : Count prepared t l) : Size (present n t) l := by
  obtain ⟨w,nd,le,mem⟩:=h
  let f (d : Nat) := (dxAt n (t+d),depthAt n (t+d))
  have site (d : Nat) (x z : Int) : f d=(x,z) ↔ atSite prepared (t+d)=point n x z := by
    simp only [f,dxAt,depthAt,atSite,point,Prod.mk.injEq];omega
  refine ⟨w.map f,?_,by simp [le],?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b u v ne he
    apply ne
    apply once ((mem _).mp u) ((mem _).mp v)
    exact ((site a _ _).mp he).trans ((site b _ _).mp rfl).symm
  · intro x z; simp only [List.mem_map,mem,site,present]

theorem measured {n t l r} {x z} (head : atSite prepared t=point n x z)
    (a : Size (present n t) l) (b : Near (present n t) x z r) :
    ∀ i j, Count prepared t i ∧ MaxRadius prepared t j ↔ i=l ∧ j=r := by
  have rad : MaxRadius prepared t r := by
    have norm {d u v} (e : atSite prepared (t+d)=point n u v) :
        dist prepared t d=(u-x).natAbs+(v-z).natAbs := by
      unfold dist
      simp only [atSite,point,Prod.mk.injEq] at e head
      rw [e.1,e.2,head.1,head.2];congr 2 <;> omega
    constructor
    · obtain ⟨u,v,⟨d,live,eq⟩,len⟩:=b.2
      obtain ⟨p,h⟩:=isLive.mp live
      exact ⟨d,p,h,(norm eq).trans len⟩
    · rintro j ⟨d,p,h,rfl⟩
      have e : atSite prepared (t+d)=point n (dxAt n (t+d)) (depthAt n (t+d)) := by
        simp [atSite,dxAt,depthAt,point];omega
      rw [norm e]
      exact b.1 _ _ ⟨d,isLive.mpr ⟨p,h⟩,e⟩
  intro i j
  constructor
  · rintro ⟨c,y⟩
    exact ⟨sizeEq (boxCount c) a,Nat.le_antisymm (rad.2 _ y.1) (y.2 _ rad.1)⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨m,s,u⟩:=seedBracket t
    have e:=complete s u
    exact ⟨sizeEq (boxCount e) a ▸ e,rad⟩

theorem previous {n t} (ht : 20114 ≤ t) (x z : Int) :
    present n t x z ↔ if point n x z = atSite prepared t then colour prepared t ≠ 0
                    else present n (t+1) x z := by
  unfold present
  split
  next eq =>
    constructor
    · rintro ⟨d,⟨⟨c,f⟩,_⟩,r⟩
      have : d=0 := by
        by_cases e : d=0
        · exact e
        exact False.elim (f 0 (by omega) (eq.symm.trans r.symm))
      simpa [this] using c
    · intro c
      exact ⟨0,⟨⟨c,by intros;omega⟩,plantedCleared ht c⟩,eq.symm⟩
  next ne =>
    constructor
    · rintro ⟨d,⟨⟨c,f⟩,a,h,b⟩,r⟩
      have d0 : d≠0 := by rintro rfl;exact ne r.symm
      refine ⟨d-1,?_⟩
      rw [show t+1+(d-1)=t+d by omega] <;> try skip
      refine ⟨⟨⟨?_,?_⟩,a,by omega,?_⟩,r⟩ <;> rw [show t+1+(d-1)=t+d by omega]
      · exact c
      · intro j u;rw [Nat.add_assoc,Nat.add_comm 1 j];exact f _ (by omega)
      · exact b
    · rintro ⟨d,⟨⟨c,f⟩,a,h,b⟩,r⟩
      have a0 : a≠t := by rintro rfl;exact ne (b.trans r).symm
      refine ⟨1+d,⟨⟨?_,?_⟩,a,by omega,?_⟩,?_⟩ <;> rw [←Nat.add_assoc]
      · exact c
      · intro j u
        by_cases h0 : j=0
        · subst j;exact Ne.symm ne ∘ (fun k => k.trans r)
        rw [show t+j=t+1+(j-1) by omega];exact f _ (by omega)
      · exact b
      · exact r

end Sweeper.Memory.Back
