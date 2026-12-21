import Edges
namespace Sweeper.Memory.Back

def bar (x l r : Int) : Region := fun a b => a=x ∧ l≤b ∧ b<r
def right (l r : Int) := bar 1 l r ⊔ₛ bar 2 l r
def left (l r : Int) := bar (-2) l r ⊔ₛ bar (-1) l r
def both (l r : Int) := left l r ⊔ₛ right l r

theorem barSize (x : Int) {l r} (h : l≤r) : Size (bar x l r) (r-l).toNat := by
  refine ⟨(List.range (r-l).toNat).map (fun (i : Nat) => (x,l+i)),?_,by simp,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro a b ne e;simp only [Prod.mk.injEq] at e;omega
  · intro a b
    simp only [List.mem_map,List.mem_range,bar,Prod.mk.injEq]
    constructor
    · rintro ⟨i,c,e,p⟩;omega
    · intro g;exact ⟨(b-l).toNat,by omega,by omega⟩

theorem rightSize {l r : Int} (h : l≤r) : Size (right l r) (2*(r-l).toNat) := by
  rw [Nat.two_mul]
  exact joinSize (barSize 1 h) (barSize 2 h) (by unfold bar; intros; omega)

theorem leftSize {l r : Int} (h : l≤r) : Size (left l r) (2*(r-l).toNat) := by
  rw [Nat.two_mul]
  exact joinSize (barSize (-2) h) (barSize (-1) h) (by unfold bar; intros; omega)

theorem bothSize {l r : Int} (h : l≤r) : Size (both l r) (4*(r-l).toNat) := by
  rw [show 4*(r-l).toNat=2*(r-l).toNat+2*(r-l).toNat by omega]
  exact joinSize (leftSize h) (rightSize h) (by unfold left right together bar;intros;omega)

theorem rightE (l r x z : Int) : right l r x z ↔ (x=1 ∨ x=2) ∧ l≤z ∧ z<r := by
  unfold right together bar;omega
theorem leftE (l r x z : Int) : left l r x z ↔ (x= -2 ∨ x= -1) ∧ l≤z ∧ z<r := by
  unfold left together bar;omega
theorem bothE (l r x z : Int) : both l r x z ↔ (x= -2 ∨ x= -1 ∨ x=1 ∨ x=2) ∧ l≤z ∧ z<r := by
  simp only [both,together,leftE,rightE];omega

def outerA (n : Nat) := right 19 (2*n-17) ⊔ₛ bot n southA
def outerC (n : Nat) := left 18 (2*n-18) ⊔ₛ bot n southB
def outerB (n q : Nat) := north q ⊔ₛ both 18 (2*n-18)
def outerD (n q k : Nat) := north q ⊔ₛ both 18 (2*k) ⊔ₛ right (2*k+3) (2*n-17) ⊔ₛ bot n southA
def outerU (n q k : Nat) := north q ⊔ₛ both 18 (2*k) ⊔ₛ left (2*k+2) (2*n-18) ⊔ₛ bot n southB

def enter (n q : Nat) := outerA n ⊔ₛ slab 0 (northA q)
def exitSet (n q : Nat) := outerC n ⊔ₛ slab 0 (northC q)
def falling (n q k : Nat) := north q ⊔ₛ both 18 (2*k) ⊔ₛ slab 0 (rowP (2*k)) ⊔ₛ
    right (2*k+1) (2*n-17) ⊔ₛ bot n southA
def climbing (n q k : Nat) := north q ⊔ₛ both 18 (2*k) ⊔ₛ left (2*k) (2*n-18) ⊔ₛ bot n southB

theorem outerFirst {n : Nat} (hn : 60≤n) : Outer n 0 aSpec (outerA n) := by
  obtain ⟨d,b,p,m⟩:=botOK n south1
  refine ⟨by simp [aSpec],?_,?_,?_,.inl ⟨rfl,rfl,rfl⟩,.inr ?_⟩
  · refine ⟨_,joinSize (rightSize (l:=19) (r:=2*n-17) (by omega)) d ?_,?_⟩
    · intro x z a h;have:=b x z h;rw [rightE] at a;omega
    · simp only [aSpec];omega
  · rintro x z (a|a) <;> simp only [aSpec]
    · rw [rightE] at a;omega
    · have:=b x z a;omega
  · rintro x z (a|a) <;> simp only [aSpec]
    · rw [rightE] at a;omega
    · have:=b x z a;omega
  · obtain ⟨x,z,i,r⟩:=p
    obtain ⟨y,w,j,s⟩:=m
    exact ⟨⟨x,z,.inr i,r⟩,y,w,.inr j,s⟩

theorem outerLast {n : Nat} (hn : 60≤n) : Outer n 0 cSpec (outerC n) := by
  obtain ⟨d,b,p,m⟩:=botOK n south2
  refine ⟨by simp [cSpec],?_,?_,?_,.inl ⟨rfl,rfl,rfl⟩,.inr ?_⟩
  · refine ⟨_,joinSize (leftSize (l:=18) (r:=2*n-18) (by omega)) d ?_,?_⟩
    · intro x z a h;have:=b x z h;rw [leftE] at a;omega
    · simp only [cSpec];omega
  · rintro x z (a|a) <;> simp only [cSpec]
    · rw [leftE] at a;omega
    · have:=b x z a;omega
  · rintro x z (a|a) <;> simp only [cSpec]
    · rw [leftE] at a;omega
    · have:=b x z a;omega
  · obtain ⟨x,z,i,r⟩:=p
    obtain ⟨y,w,j,s⟩:=m
    exact ⟨⟨x,z,.inr i,r⟩,y,w,.inr j,s⟩

theorem outerFloor {n q : Nat} (hn : 60≤n) (hq : q<3) :
    Outer n n (bSpec (northB q).length (northP q)) (outerB n q) := by
  obtain ⟨d,b,p,m,_⟩:=northOK hq
  refine ⟨by simp [bSpec],?_,?_,?_,.inr ?_,.inl ⟨rfl,rfl,rfl⟩⟩
  · refine ⟨_,joinSize d (bothSize (l:=18) (r:=2*n-18) (by omega)) ?_,?_⟩
    · intro x z a h;have:=b x z a;rw [bothE] at h;omega
    · simp only [bSpec];omega
  · rintro x z (a|a) <;> simp only [bSpec]
    · have:=b x z a;omega
    · rw [bothE] at a;omega
  · rintro x z (a|a) <;> simp only [bSpec]
    · have:=b x z a;omega
    · rw [bothE] at a;unfold northP;omega
  · obtain ⟨x,z,i,r⟩:=p
    obtain ⟨y,w,j,s⟩:=m
    exact ⟨⟨x,z,.inl i,r⟩,y,w,.inl j,s⟩

end Sweeper.Memory.Back
