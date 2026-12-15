import Runway

/-!
# Least physical period

The rational drift forces a multiple of 395. A half-cycle discrepancy
excludes the three remaining nonzero residues modulo 1580.
-/
namespace TurmiteLean.Highways.Reserve

def XPeriod (x : Nat → Int) (s p : Nat) (dx : Int) : Prop :=
  ∀ t,s≤t → x (t+p)=x t+dx

theorem repeat_x {x : Nat → Int} {s p : Nat} {dx : Int}
    (h : XPeriod x s p dx) (t k : Nat) (ht : s≤t) :
    x (t+p*k)=x t+k*dx := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]
    simp [Int.add_mul,Int.add_assoc]

theorem drift {x : Nat → Int} {s p : Nat} {dx : Int}
    (lap : ∀ t,x (t+1580)=x t+8) (h : XPeriod x s p dx) :
    1580*dx=8*(p:Int) := by
  have a := repeat_x h s 1580 (by omega)
  have b := repeat_x (x:=x) (s:=0) (p:=1580) (dx:=8) (fun i _ => lap i) s p (by omega)
  rw [Nat.mul_comm p] at a
  omega

theorem least {x : Nat → Int} {s p : Nat} {dx : Int}
    (lap : ∀ t,x (t+1580)=x t+8) (half : x 790≠x 0+4)
    (h : XPeriod x s p dx) : 1580 ∣ p := by
  have ratio := drift lap h
  have comp := repeat_x (x:=x) (s:=0) (p:=1580) (dx:=8) (fun i _ => lap i)
  have bad (m : Nat) (hm : m=1 ∨ m=2) (num : (p*m)%1580=790) : False := by
    let k := (p*m)/1580
    have eq : 0+1580*s+p*m=790+1580*(s+k) := by unfold k;omega
    have after := repeat_x h (0+1580*s) m (by omega)
    rw [eq,comp _ _ (by omega),comp 0 _ (by omega)] at after
    rcases hm with rfl|rfl <;> simp at after eq <;> omega
  by_cases ok : 1580∣p
  · exact ok
  · by_cases div : p%1580=790
    · exact False.elim (bad 1 (by omega) (by omega))
    · exact False.elim (bad 2 (by omega) (by omega))

def Highway (v : Nat → Reading) : Prop :=
  (∀ t,v (t+1580)=move 1 (v t)) ∧
  (∀ s p dx,XPeriod (fun i => (v i).cell.1) s p dx → 1580∣p ∧ 1580*dx=8*p) ∧
  (∀ q,0<q → (∃ a b : Int,∀ t,
      (v (t+q)).cell=((v t).cell.1+a,(v t).cell.2+b)) → 1580≤q)

theorem Lap.highway {P : Cell → Prop} {s ref : Walk} (a : Lap P ref)
    (h : Aligned P ref s 0) :
    Highway (fun i => (execute s.head i).observe) := by
  let x := fun i => (run s i).head.cell.1
  have base (i : Nat) : x (i+1580)=x i+8 := by
    have loc := congrArg (fun v => v.cell.1) (a.later h i).1
    simpa [move,State.observe,shift,x] using loc
  have start : x 790≠x 0+4 := a.midpoint h
  constructor
  · intro t
    simp only [←project]
    exact (a.later h t).1
  constructor
  · intro i q dx rep
    have exactX : XPeriod x i q dx := by
      simpa only [XPeriod,x,project,State.observe] using rep
    exact ⟨least base start exactX,drift base exactX⟩
  · rintro q pos ⟨u,v,rep⟩
    have exactX : XPeriod x 0 q u := by
      intro t _
      simp only [x,project]
      exact congrArg Prod.fst (rep t)
    exact Nat.le_of_dvd pos (least base start exactX)

end TurmiteLean.Highways.Reserve
#print axioms TurmiteLean.Highways.Reserve.Lap.highway
