import Strips
namespace Sweeper.Memory.Back

theorem shiftSouth (n : Nat) (x z : Int) :
    bot n southB x z ↔ bot (n+1) southA (x+3) (z+1) ∨
    (x= -2 ∨ x= -1) ∧ 2*(n:Int)-18≤z ∧ z<2*(n:Int)-16 := by
  have e := shiftFloor.mem_iff (a:=(x+3,z+1-2*((n+1:Nat):Int)))
  have f : bot n southB x z ↔ (x+3,z+1-2*((n+1:Nat):Int))∈
      southB.map (fun a => (a.1+3,a.2-1)) := by
    rw [List.mem_map]
    constructor
    · intro h;exact ⟨(x,z-2*n),h,by change (x+3,z-2*n-1)=(x+3,z+1-2*((n+1:Nat):Int));simp only [Prod.mk.injEq];grind only⟩
    · rintro ⟨⟨u,v⟩,i,w⟩;simp only [Prod.mk.injEq] at w
      unfold bot slab
      rwa [show (x,z-2*n)=(u,v) by simp only [Prod.mk.injEq];grind only]
  rw [f,e]
  simp only [rowR,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,bot,slab]
  grind only

theorem turnAround {n q : Nat} (hn : 60≤n) (hq : q<3) (x z : Int) :
    exitSet n q x z ↔ enter (n+1) ((q+1)%3) (x+3) (z+1) := by
  have e:=(northOK hq).2.2.2.2.2 x z
  simp only [exitSet,enter,outerA,outerC,together,rightE,leftE,e,shiftSouth]
  grind only

theorem inBound {n q : Nat} (hq : q<3) (x z : Int) (h : enter n q x z) : x≤18 := by
  rcases h with (r|r)|r
  · rw [rightE] at r;grind only
  · exact ((botOK n south1).2.1 _ _ r).2.1
  · exact (northOK hq).2.2.2.2.1 _ _ r

theorem appendSlab {s t : List Site} (h x z : Int) :
    slab h (s++t) x z ↔ slab h s x z ∨ slab h t x z := List.mem_append

theorem frameP (a h x z : Int) : slab h (rowP a) x z ↔
    (x= -1 ∨ x=0 ∨ x=1 ∨ x=2) ∧ z=h+a := by
  simp only [slab,rowP,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq];grind only
theorem frameR (a h x z : Int) : slab h (rowR a) x z ↔
    (x=1 ∨ x=2) ∧ z=h+a := by
  simp only [slab,rowR,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq];grind only
theorem frameL (a h x z : Int) : slab h (rowL a) x z ↔
    (x= -2 ∨ x= -1) ∧ z=h+a := by
  simp only [slab,rowL,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq];grind only

theorem seamA {n : Nat} (q : Nat) (_hn : 60≤n) :
    (outerA n ⊔ₛ slab 0 (northB q ++ rowP 18)) = falling n q 9 := by
  funext x z;apply propext
  simp only [outerA,together,appendSlab,frameP,falling,north,rightE,bothE];grind only

theorem seamD {n k : Nat} (q : Nat) (lo : 9≤k) (hi : k+10≤n) :
    (outerD n q k ⊔ₛ slab (2*k) downPre)=falling n q k ∧
    (outerD n q k ⊔ₛ slab (2*k) downPost)=falling n q (k+1) := by
  constructor <;> funext x z <;> apply propext <;>
    simp only [outerD,together,downPre,downPost,rowM,appendSlab,frameP,frameR,frameL,
      falling,rightE,bothE] <;> grind only

theorem seamB {n : Nat} (q : Nat) (hn : 60≤n) :
    (outerB n q ⊔ₛ slab (2*n) (rowP (-18)++southA))=falling n q (n-9) ∧
    (outerB n q ⊔ₛ slab (2*n) southB)=climbing n q (n-9) := by
  constructor <;> funext x z <;> apply propext <;>
    simp only [outerB,together,appendSlab,frameP,falling,climbing,rightE,bothE,leftE,bot] <;> grind only

theorem seamU {n k : Nat} (q : Nat) (lo : 9≤k) (hi : k+10≤n) :
    (outerU n q k ⊔ₛ slab (2*k) upPre)=climbing n q (k+1) ∧
    (outerU n q k ⊔ₛ slab (2*k) upPost)=climbing n q k := by
  constructor <;> funext x z <;> apply propext <;>
    simp only [outerU,together,upPre,upPost,rowM,appendSlab,frameR,frameL,climbing,leftE,bothE] <;> grind only

theorem seamC (n q : Nat) : (outerC n ⊔ₛ slab 0 (northB q))=climbing n q 9 := by
  funext x z;apply propext
  simp only [outerC,together,climbing,north,bothE,leftE];grind only
end Sweeper.Memory.Back
