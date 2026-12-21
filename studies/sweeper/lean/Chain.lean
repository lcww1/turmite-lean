import SetWalk
namespace Sweeper.Memory.Back
abbrev Profile := Nat → Nat → Prop
def holds (n t : Nat) (b : Region) (X : Int) :=
   ∀ x z, X≤x → (present n t x z ↔ b x z)
def follows (n t : Nat) (w : List Event) := ∀ i e, w[i]?=some e →
    atSite prepared (t+i)=point n e.x e.z ∧ colour prepared (t+i)=e.c
def hits (t u l r : Nat) := ∃ i, t ≤ i ∧ i<u ∧ Count prepared i l ∧ MaxRadius prepared i r
def Tracks (n : Nat) (w : List Event) (a b : Region) (f : Profile) :=
    ∀ t, 20114≤t → follows n t w →
      (∀ X, holds n (t+w.length) b X → holds n t a X) ∧
      (present n (t+w.length)=b → ∀ l r, hits t (t+w.length) l r ↔ f l r)

theorem allHolds {n u v a b} (h : ∀ X, holds n v b X → holds n u a X)
    (p : present n v=b) : present n u=a := by
  funext x z;apply propext
  exact h x (by unfold holds;rw [p];simp) x z (by omega)

def union (p q : Profile) : Profile := fun i j => p i j ∨ q i j
infixr:60 " ⊔ₚ " => union

theorem followsApp {n t a b} (h : follows n t (a++b)) :
   follows n t a ∧ follows n (t+a.length) b := by
  constructor
  · intro i e hi;apply h;rw [first _ _ (List.getElem?_eq_some_iff.mp hi).choose,hi]
  · intro i e hi;rw [Nat.add_assoc];apply h
    rw [later _ _ (by omega),show a.length+i-a.length=i by omega,hi]

theorem concat {n a b u v z f g} (p : Tracks n a u v f) (q : Tracks n b v z g) :
    Tracks n (a++b) u z (f ⊔ₚ g) := by
  intro t ht fw
  obtain ⟨x,y⟩:=followsApp fw
  obtain ⟨r,s⟩:=p t ht x
  obtain ⟨e,h⟩:=q _ (by omega) y
  rw [List.length_append,←Nat.add_assoc]
  refine ⟨fun X d => r X (e X d),?_⟩
  intro endp l m
  rw [union,←s (allHolds e endp),←h endp]
  constructor
  · rintro ⟨i,lw,up,c⟩
    by_cases d : i<t+a.length
    · exact .inl ⟨i,lw,d,c⟩
    · exact .inr ⟨i,by omega,up,c⟩
  · rintro (⟨i,a,b,c⟩|⟨i,a,b,c⟩) <;> exact ⟨i,by omega,by omega,c⟩

theorem nilTrack {n a} : Tracks n [] a a (fun _ _ => False) := by
  intro t ht f
  simp only [List.length_nil,Nat.add_zero]
  refine ⟨fun _ h=>h,?_⟩
  intro _ i j
  simp only [hits,iff_false];rintro ⟨r,x,y,_⟩;omega

theorem stepTrack {n a b l r} {e : Event}
    (eq : ∀ x z, a x z ↔ if x=e.x ∧ z=e.z then e.c ≠ 0 else b x z)
    (s : Size a l) (near : Near a e.x e.z r) :
    Tracks n [e] a b (fun i j=>i=l ∧ j=r) := by
  intro t ht f
  have head:=f 0 e rfl
  rw [Nat.add_zero] at head
  have back : ∀ X, holds n (t+[e].length) b X → holds n t a X := by
    intro X h x z le
    have m : point n x z = point n e.x e.z ↔ x=e.x ∧ z=e.z := by
      simp only [point,Prod.mk.injEq];omega
    rw [previous ht,head.1,head.2,eq]
    simp only [m]
    split
    · rfl
    · exact h x z le
  refine ⟨back,?_⟩
  intro endp i j
  have a0:=allHolds back endp
  rw [←a0] at s near
  change _ ↔ i=l ∧ j=r
  rw [←measured head.1 s near]
  simp only [hits,List.length_singleton]
  constructor
  · rintro ⟨u,d,v,h⟩
    rwa [show u=t by omega] at h
  · exact fun h=>⟨t,by omega,by omega,h⟩

theorem asProfile {n w u v f g} (p : Tracks n w u v f)
    (eq : ∀ i j, f i j ↔ g i j) : Tracks n w u v g := by
  have : f=g := by funext a b;exact propext (eq a b)
  exact this ▸ p

end Sweeper.Memory.Back
