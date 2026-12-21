import Packages
namespace Sweeper.Memory.Back
open Shape
set_option maxRecDepth 4096
attribute [local irreducible] northA northB northC southA southB listA listB listC listD listU

theorem riseZero (w : List Event) : rise 0 w=w := by
  have h : liftY 0=id := by funext x;cases x;simp [liftY]
  simp [rise,h]
theorem downSum (y : Int) (l r : Nat) : descent dropTile y (l+r) =
    descent dropTile y l ++ descent dropTile (y+2*l) r := by
  induction l generalizing y with
  | zero => simp [descent]
  | succ l ih =>
    rw [Nat.succ_add,descent,descent,ih,List.append_assoc]
    rw [show y+2+2*(l:Int)=y+2*(l.succ:Int) by omega]

theorem upSum (y : Int) (l r : Nat) : ascent riseTile y (l+r) =
    ascent riseTile (y+2*l) r ++ ascent riseTile y l := by
  induction r with
  | zero => simp [ascent]
  | succ r ih =>
    rw [Nat.add_succ,ascent,ih,ascent,List.append_assoc]
    rw [show y+2*(l:Int)+2*(r:Int)=y+2*((l+r:Nat):Int) by omega]

theorem scheduleParts (q n : Nat) (h : 60≤n) : schedule q n =
    firstWord q ++ (descent dropTile 18 (n-18) ++ (rise (2*n) (floorWord q) ++
      (ascent riseTile 18 (n-18) ++ lastWord q))) := by
  have down : descent dropTile 0 n =
      descent dropTile 0 9 ++ descent dropTile 18 (n-18) ++ descent dropTile (2*n+ -18) 9 := by
    have k:=downSum 0 9 (n-18+9)
    rw [show 9+(n-18+9)=n by omega,downSum _ (n-18) 9,←List.append_assoc] at k
    rw [show (0:Int)+2*↑(9:Nat)=18 by decide,show (18:Int)+2*↑(n-18)=2*n+ -18 by omega] at k
    exact k
  have up : ascent riseTile 0 n =
      ascent riseTile (2*n+ -18) 9 ++ ascent riseTile 18 (n-18) ++ ascent riseTile 0 9 := by
    have k:=upSum 0 9 (n-18+9)
    rw [show 9+(n-18+9)=n by omega,upSum _ (n-18) 9] at k
    rw [show (0:Int)+2*↑(9:Nat)=18 by decide,show (18:Int)+2*↑(n-18)=2*n+ -18 by omega] at k
    exact k
  simp only [schedule,firstWord,floorWord,lastWord,down,up,riseApp,riseD,riseU,List.append_assoc]

theorem downStep {n k q : Nat} (hn : 60≤n) (hq : q<3) (lo : 9≤k) (hi : k+10≤n) :
    Tracks n (rise (2*k) dropTile) (falling n q k) (falling n q (k+1)) (fits (listD q) n k) := by
  have t:=replay hn (outerDown hn hq lo hi) (proofD q hq)
  rwa [(seamD q lo hi).1,(seamD q lo hi).2] at t
theorem upStep {n k q : Nat} (hn : 60≤n) (hq : q<3) (lo : 9≤k) (hi : k+10≤n) :
    Tracks n (rise (2*k) riseTile) (climbing n q (k+1)) (climbing n q k) (fits (listU q) n k) := by
  have t:=replay hn (outerUp hn hq lo hi) (proofU q hq)
  rwa [(seamU q lo hi).1,(seamU q lo hi).2] at t

def through (w : List Slot) (n m : Nat) : Profile := fun l r =>
   ∃ j, 9≤j ∧ j<9+m ∧ fits w n j l r

theorem throughMore (w : List Slot) (n m l r : Nat) :
    through w n (m+1) l r ↔ through w n m l r ∨ fits w n (9+m) l r := by
  constructor
  · rintro ⟨j,a,b,c⟩
    by_cases e : j=9+m
    · exact .inr (e ▸ c)
    · exact .inl ⟨j,a,by omega,c⟩
  · rintro (⟨j,a,b,c⟩|c)
    · exact ⟨j,a,by omega,c⟩
    · exact ⟨_,by omega,by omega,c⟩

theorem downLength {n q} (hn : 60≤n) (hq : q<3) (m : Nat) (hi : m+18≤n) :
    Tracks n (descent dropTile 18 m) (falling n q 9) (falling n q (9+m))
      (through (listD q) n m) := by
  induction m with
  | zero =>
    rw [descent,Nat.add_zero]
    apply asProfile nilTrack;intro i j;simp only [through];grind
  | succ m ih =>
    have e := downSum 18 m 1
    have one (y : Int) : descent dropTile y 1=rise y dropTile := by rw [descent,descent,List.append_nil]
    rw [one,show 18+(2:Int)*m=2*((9+m:Nat):Int) by omega] at e
    rw [e,Nat.add_succ]
    apply asProfile (concat (ih (by omega)) (downStep hn hq (by omega) (by omega)))
    exact fun i j => (throughMore _ _ _ _ _).symm

theorem upLength {n q} (hn : 60≤n) (hq : q<3) (m : Nat) (hi : m+18≤n) :
    Tracks n (ascent riseTile 18 m) (climbing n q (9+m)) (climbing n q 9)
      (through (listU q) n m) := by
  induction m with
  | zero =>
    rw [ascent,Nat.add_zero]
    apply asProfile nilTrack;intro i j;simp only [through];grind
  | succ m ih =>
    rw [ascent,show 18+(2:Int)*m=2*((9+m:Nat):Int) by omega,Nat.add_succ]
    apply asProfile (concat (upStep hn hq (by omega) (by omega)) (ih (by omega)))
    intro i j;rw [throughMore];exact or_comm

def profile (q n : Nat) :=
   fits (listA q) n 0 ⊔ₚ through (listD q) n (n-18) ⊔ₚ fits (listB q) n n ⊔ₚ
   through (listU q) n (n-18) ⊔ₚ fits (listC q) n 0

theorem traversal {n q} (hn : 60≤n) (hq : q<3) :
    Tracks n (schedule q n) (enter n q) (exitSet n q) (profile q n) := by
  have a:=replay hn (outerFirst hn) (proofA q hq)
  have b:=replay hn (outerFloor hn hq) (proofB q hq)
  have c:=replay hn (outerLast hn) (proofC q hq)
  have d:=downLength hn hq (n-18) (by omega)
  have u:=upLength hn hq (n-18) (by omega)
  rw [show (2:Int)*(↑(0:Nat))=0 by decide,riseZero,seamA q hn] at a
  rw [(seamB q hn).1,(seamB q hn).2] at b
  rw [show (2:Int)*(↑(0:Nat))=0 by decide,riseZero,seamC] at c
  rw [show 9+(n-18)=n-9 by omega] at d u
  rw [scheduleParts q n hn]
  exact concat a (concat d (concat b (concat u c)))

end Sweeper.Memory.Back
