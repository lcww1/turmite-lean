import MainProof
namespace Sweeper.Memory
open Shape Affine Affine.Census
attribute [local irreducible] S
theorem clock107 : S 107=I := by
  unfold S
  rw [stepTime 106 0 0 (by decide), stepTime 105 0 0 (by decide),
      show (105:Nat) = 3*35 by rfl, triple_time 35 0]
  rfl

theorem clock109 : S 109=I+7040 := by
  rw [show 109=107+1+1 by rfl,Sstep,Sstep,clock107]
  decide +kernel

theorem shortGap : MaxGap prepared (I+10435) 7228 := by
  have h:=Census.preparedGap (n:=109) (j:=3395) (by decide) (by decide)
  rw [clock109] at h
  exact h

theorem lastOldRead : Link prepared I 10434 98 := by
  have tr:=wholeTrace (n:=107) (k:=13) (by decide) (by decide)
  have v:=ledger (by decide) tr (Nat.le_refl _) (base _ _)
  let z : Arc := ⟨⟨0,-97⟩,⟨72,2731⟩⟩
  have m : z∈recovered (107%3) := by
    rw [show 107%3=2 by rfl,fromWalk2];decide +kernel
  obtain ⟨a,b,_,_,g,u⟩:=v.valid z m
  unfold EdgeArc at u
  rw [clock107,show z.l.eval ((107:Nat):Int)= -97 by decide,show z.r.eval ((107:Nat):Int)=10435 by decide] at u
  rw [link_gap,show I-98=a by omega,show I+10434=b by omega]
  exact ⟨by decide,by decide,g⟩

/-- The latest use of any live record crossing the entrance is exact.
The switch to the shorter gap at offset 10435 excludes all older writers. -/
theorem lastCrossing : Peak (Live prepared I) 10434 := by
  refine ⟨isLive.mpr ⟨98,lastOldRead⟩,?_⟩
  intro d h
  obtain ⟨p,l⟩:=isLive.mp h
  have pos:=l.2.1
  by_cases a : d<10435
  · omega
  have k : Link prepared (I+10435) (d-10435) (10435+p) := by
    rw [slide _ _ _ _ _ (by omega),show 10435+(d-10435)=d by omega,show 10435+p-10435=p by omega]
    exact l
  have v:=shortGap.2 _ ⟨_,_,k,rfl⟩
  omega

theorem lastBlankCrossing (e : Entry) : Peak (Live real E) 10434 := by
  have h (d : Nat) : Live real E d ↔ Live prepared I d := matchLive e 0 d
  simpa only [Peak,h] using lastCrossing

theorem mature (e : Entry) (t d p : Nat) (h : 10435≤t+d) :
    Link real (E+t) d p ↔ Link prepared (I+t) d p := by
  by_cases k : p≤t
  · exact within e t d p k
  rw [slide _ _ _ _ _ (by omega),slide prepared _ _ _ _ (by omega)]
  constructor
  · intro g
    have := (lastBlankCrossing e).2 (t+d) (isLive.mpr ⟨_,g⟩)
    omega
  · intro g
    have := lastCrossing.2 (t+d) (isLive.mpr ⟨_,g⟩)
    omega

theorem countRadiusNow (e : Entry) (t : Nat) :
    Count real (E+t)=Count prepared (I+t) ∧ MaxRadius real (E+t)=MaxRadius prepared (I+t) := by
  have a (d : Nat):=matchLive e t d
  have b (d : Nat):=matchDistance e t d
  have r (s : PSt) (u j : Nat) : (∃ d p, Record s u d p j) ↔ ∃ d, Live s u d ∧ dist s u d=j := by
    constructor
    · rintro ⟨d,p,l,k⟩;exact ⟨d,isLive.mpr ⟨p,l⟩,k⟩
    · rintro ⟨d,h,k⟩;obtain ⟨p,v⟩:=isLive.mp h;exact ⟨d,p,v,k⟩
  constructor <;> funext m <;> apply propext
  · simp only [Count,a]
  · simp only [MaxRadius,Peak,r,a,b]

theorem blankFrom107 (e : Entry) {n : Nat} (h : 107≤n) :
    Extrema (inCycle real D n) n (constants (n%3)) := by
  apply Back.byEquality (by omega)
  intro t l
  have m:=seedMono h
  rw [clock107] at m
  have w:=countRadiusNow e (t-I)
  rwa [show E+(t-I)=D+t by have : E=D+I:=rfl;omega,show I+(t-I)=t by omega] at w

theorem gapFromSwitch (e : Entry) {n j : Nat} (hn : 60≤n) (hj : j<clockQ (n%3) n)
    (atCut : I+10435≤S n+j) :
    MaxGap real (D+(S n+j)) (longest (n%3) n j) := by
  let t:=S n+j-I
  have k : I+t=S n+j := by unfold t; omega
  have u : E+t=D+(S n+j) := by have : E=D+I:=rfl;omega
  have v (d p : Nat) := mature e t d p (by omega)
  rw [←u]
  have m:=Census.preparedGap hn hj
  rw [←k] at m
  simpa only [MaxGap,Peak,v] using m

theorem exactFrom110 (e : Entry) : ExactCycles real D 110 := by
  intro n hn
  refine ⟨blankFrom107 e (by omega),?_⟩
  intro j hj
  apply gapFromSwitch e (by omega) hj
  have a:=seedMono hn
  rw [show 110=109+1 by rfl,Sstep,clock109,show clockQ (109%3) 109=3698 by decide] at a
  exact Nat.le_trans (show I+10435≤I+7040+3698 by decide) (Nat.le_trans a (Nat.le_add_right _ _))

open Back Band
set_option maxRecDepth 200000
set_option maxHeartbeats 200000000
theorem atEntrance : Count prepared I 578 ∧ MaxRadius prepared I 256 := by
  have eq : present 107 I=enter 107 2 := by
    rw [←clock107]
    exact allHolds (crossCycle (n:=107) (by decide)).1 (exitExact (by decide))
  let e : Event := ⟨0,-23,0⟩
  let u : Slot := ⟨top,150,17,42⟩
  have head : atSite prepared I=point 107 e.x e.z := by
    rw [←clock107]
    exact (actual (n:=107) (i:=0) (e:=e) (by decide) (by decide +kernel)).1
  have good : clean aSpec (northA 2) := by
    have h : (northA 2).all (fun p => localOK aSpec p.1 p.2) := by decide +kernel
    exact ⟨by decide +kernel,fun x z =>List.all_eq_true.mp h (x,z)⟩
  have right : correct aSpec e (northA 2).length u := by decide +kernel
  have o:=outerFirst (n:=107) (by decide)
  have a : Size (present 107 I) 578 := by rw [eq];exact area o good right
  have b : Near (present 107 I) e.x e.z 256 := by
    rw [eq]
    exact jointRadius (by decide) o good right
  exact (measured head a b 578 256).mpr ⟨rfl,rfl⟩

theorem blankAtEntrance (e : Entry) : Count real E 578 ∧ MaxRadius real E 256 := by
  have h:= countRadiusNow e 0
  rw [Nat.add_zero,Nat.add_zero] at h
  rw [h.1,h.2];exact atEntrance

end Sweeper.Memory
#print axioms Sweeper.Memory.atEntrance
#print axioms Sweeper.Memory.blankAtEntrance
#print axioms Sweeper.Memory.lastCrossing
#print axioms Sweeper.Memory.lastBlankCrossing
#print axioms Sweeper.Memory.blankFrom107
#print axioms Sweeper.Memory.gapFromSwitch
#print axioms Sweeper.Memory.exactFrom110
