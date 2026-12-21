import Chain
namespace Sweeper.Memory.Back
open Shape Band
structure Setup where
  zone : Band
  lo : Int
  hi : Int
  base : Int
  p : Int
  m : Int
  u : Int
  v : Int

def localOK (c : Setup) (x z : Int) := decide
   (c.lo ≤ z ∧ z ≤ c.hi ∧ -18 ≤ x ∧ x ≤ 18 ∧ -31 ≤ z ∧ z ≤ 31 ∧
     (c.zone=mid → -2≤x ∧ x≤2 ∧ 0≤z ∧ z≤2))
def lineA (c : Setup) (e : Event) := max (c.p-e.x) (c.m+e.x)+e.z
def lineB (c : Setup) (e : Event) := max (c.u-e.x) (c.v+e.x)-e.z
def correct (c : Setup) (e : Event) (len : Nat) (s : Slot) :=
   localOK c e.x e.z && decide (s.zone=c.zone ∧ (s.l:Int)=c.base+len ∧
       (s.a:Int)=lineA c e ∧ (s.b:Int)=lineB c e)

structure Outer (n k : Nat) (c : Setup) (f : Region) : Prop where
  site : (c.zone=top → k=0) ∧ (c.zone=bottom → k=n) ∧ k≤n
  length : ∃ i, Size f i ∧ (i:Int)=4*n+4*k+c.base
  apart : ∀ x z, f x z → z<2*(k:Int)+c.lo ∨ 2*(k:Int)+c.hi<z
  caps : ∀ x z, f x z → x-z≤c.p ∧ -x-z≤c.m ∧ x+z≤2*(n:Int)+c.u ∧ -x+z≤2*(n:Int)+c.v
  north : c.zone=top ∧ c.p=40 ∧ c.m=40 ∨
     (∃ x z, f x z ∧ x-z=c.p) ∧ (∃ x z, f x z ∧ -x-z=c.m)
  south : c.zone=bottom ∧ c.u=40 ∧ c.v=40 ∨
     (∃ x z, f x z ∧ x+z=2*(n:Int)+c.u) ∧ (∃ x z, f x z ∧ -x+z=2*(n:Int)+c.v)

theorem farRadius {n k c f e len s} (h : 60≤n) (o : Outer n k c f)
    (g : correct c e len s) :
    Near f e.x (e.z+2*(k:Int)) (radius s n k) := by
  simp only [correct,localOK,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨b,_,_,a,d⟩:=g
  unfold lineA at a
  unfold lineB at d
  obtain ⟨_,_,_,_,_,_,_⟩ := b
  obtain ⟨t,w,bk⟩:=o.site
  have upper (x z : Int) (i : f x z) :
      (x-e.x).natAbs+(z-(e.z+2*(k:Int))).natAbs ≤ radius s n k := by
    obtain ⟨_,_,_,_⟩:=o.caps x z i
    unfold radius
    omega
  refine ⟨upper,?_⟩
  by_cases large : 2*k+s.a ≥ 2*(n-k)+s.b
  · rcases o.north with ⟨ts,p,m⟩|⟨⟨x,z,r,l⟩,⟨u,v,i,j⟩⟩
    · have:=t ts;omega
    · by_cases sign : c.m+e.x ≤ c.p-e.x
      · have:=upper x z r;refine ⟨x,z,r,?_⟩;unfold radius at *;omega
      · have:=upper u v i;refine ⟨u,v,i,?_⟩;unfold radius at *;omega
  · rcases o.south with ⟨ts,p,m⟩|⟨⟨x,z,r,l⟩,⟨u,v,i,j⟩⟩
    · have:=w ts;omega
    · by_cases sign : c.v+e.x ≤ c.u-e.x
      · have:=upper x z r;refine ⟨x,z,r,?_⟩;unfold radius at *;omega
      · have:=upper u v i;refine ⟨u,v,i,?_⟩;unfold radius at *;omega

def clean (c : Setup) (v : List Site) := v.Nodup ∧ ∀ x z, (x,z)∈v → localOK c x z

theorem area {n k c f v e s} (o : Outer n k c f) (h : clean c v)
    (g : correct c e v.length s) :
    Size (f ⊔ₛ slab (2*k) v) (count s n k) := by
  obtain ⟨i,a,b⟩:=o.length
  have x:=joinSize a (slabSize (2*k) h.1) (by
    intro x z l r
    have p:=o.apart x z l
    have u:=h.2 x (z-2*k) r
    simp only [localOK,decide_eq_true_eq] at u
    omega)
  simp only [correct,Bool.and_eq_true,decide_eq_true_eq] at g
  rwa [show count s n k=i+v.length by unfold count;omega]

theorem jointRadius {n k c f v e s} (hn : 60≤n) (o : Outer n k c f)
    (h : clean c v) (g : correct c e v.length s) :
    Near (f ⊔ₛ slab (2*k) v) e.x (e.z+2*(k:Int)) (radius s n k) := by
  obtain ⟨a,x,z,i,b⟩:=farRadius hn o g
  refine ⟨?_,x,z,.inl i,b⟩
  rintro u w (r|r)
  · exact a _ _ r
  · have l:=h.2 u (w-2*k) r
    simp only [correct,localOK,Bool.and_eq_true,decide_eq_true_eq] at l g
    obtain ⟨t,b,k0⟩:=o.site
    unfold radius
    cases eq:c.zone with
    | top => have:=t eq;omega
    | bottom => have:=b eq;omega
    | mid =>
      have := l.2.2.2.2.2.2 eq
      have := g.1.2.2.2.2.2.2 eq
      omega
end Sweeper.Memory.Back
