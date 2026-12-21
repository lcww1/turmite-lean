import Boundary
namespace Sweeper.Memory

def D : Nat := 12676236633

structure Observation (i : Nat) : Prop where
  x : (runP (D+i) real).x = (runP i prepared).x - 1549
  y : (runP (D+i) real).y = (runP i prepared).y - 956
  heading : (runP (D+i) real).h = (runP i prepared).h
  read : colour real (D+i) = colour prepared i

def Prefix : Prop := ∀ i, i < I → Observation i
def Prior (i : Nat) : Prop := ∃ a, a < i ∧ atSite prepared a = atSite prepared i

/- One finite ideal-seed condition. First reads of planted cells are not links. -/
structure SeedEnd : Prop where
  last : colour prepared 1863 ≠ 0 ∧ ¬ Prior 1863
  clear : ∀ i, 1864 ≤ i → i < I → colour prepared i ≠ 0 → Prior i

theorem observations (e : Entry) (u : Prefix) (i : Nat) : Observation i := by
  by_cases h : i < I
  · exact u i h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have r := aligned e t
  constructor <;> rw [← Nat.add_assoc,show D + I = E by rfl]
  · exact r.x
  · exact r.y
  · exact r.h
  · exact matchRead e t

variable (o : ∀ i, Observation i)

theorem eventSite (i j : Nat) (a : Observation i) (b : Observation j) :
    atSite real (D+i) = atSite real (D+j) ↔ atSite prepared i = atSite prepared j := by
  simp only [atSite,a.x,a.y,b.x,b.y,Prod.mk.injEq]
  omega

include o in
theorem earlyDue (t d : Nat) : Due real (D+t) d ↔ Due prepared t d := by
  simp only [Due,Ne,Nat.add_assoc,(o _).read,eventSite _ _ (o _) (o _)]

theorem written (se : SeedEnd) (i : Nat) (hi : 1864 ≤ i) (nz : colour prepared i ≠ 0) :
    Prior i := by
  by_cases h : i < I
  · exact se.clear i hi h nz
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have due : Due prepared (I+t) 0 := ⟨nz,fun j hj => by omega⟩
  have zero : prepared.p (runP (I+t+0) prepared).x (runP (I+t+0) prepared).y = 0 := by
    rw [Nat.add_zero]
    apply (good_ideal (initial0 0).g 0 (-14)).2.1
    have := west t
    omega
  exact (due_write prepared due zero).2

include o in
theorem earlyLive (se : SeedEnd) (t d : Nat) (hi : 1864 ≤ t+d) :
    Live real (D+t) d ↔ Live prepared t d := by
  constructor
  · intro v
    have due := (earlyDue o t d).mp v.1
    obtain ⟨a,h,r⟩ := written se _ hi due.1
    refine ⟨due,a,?_,r⟩
    by_cases k : t ≤ a
    · have b := due.2 (a-t) (by omega)
      rw [show t+(a-t)=a by omega] at b
      exact False.elim (b r)
    omega
  · intro v
    exact due_write _ ((earlyDue o t d).mpr v.1) rfl

include o in
theorem lastFailure (se : SeedEnd) :
    Live real (D+1863) 0 ∧ ¬ Live prepared 1863 0 := by
  have due : Due prepared 1863 0 := ⟨se.last.1,fun j hj => by omega⟩
  exact ⟨due_write _ ((earlyDue o _ _).mpr due) rfl,fun v => se.last.2 v.2⟩

include o in
theorem earlyLink (se : SeedEnd) (t d p : Nat) (hi : 1864 ≤ t+d) :
    Link real (D+t) d p ↔ Link prepared t d p := by
  have same (j : Nat) (h : j ≤ t) :
      atSite real (D+t-j) = atSite real (D+t+d) ↔ atSite prepared (t-j) = atSite prepared (t+d) := by
    rw [show D+t-j=D+(t-j) by omega,Nat.add_assoc]
    exact eventSite _ _ (o _) (o _)
  constructor
  · rintro ⟨due,v,k,r,b⟩
    have u := (earlyDue o t d).mp due
    obtain ⟨a,ha,sa⟩ := ((earlyLive o se t d hi).mp ⟨due,_,by omega,r⟩).2
    have pt : p ≤ t := by
      by_cases c : t < p
      · apply False.elim
        apply b (t-a) (by omega) (by omega)
        apply (same _ (by omega)).mpr
        rwa [show t-(t-a)=a by omega]
      omega
    exact ⟨u,v,pt,(same p pt).mp r,fun j l w z => b j l w ((same j (by omega)).mpr z)⟩
  · rintro ⟨due,v,k,r,b⟩
    exact ⟨(earlyDue o t d).mpr due,v,by omega,(same p k).mpr r,
      fun j l w z => b j l w ((same j (by omega)).mp z)⟩

include o in
theorem earlyDistance (t d : Nat) : dist real (D+t) d = dist prepared t d := by
  simp only [dist,Nat.add_assoc,(o _).x,(o _).y]
  rw [show ∀ x y c : Int, x-c-(y-c)=x-y from fun _ _ _ => by omega]
  rw [show ∀ x y c : Int, x-c-(y-c)=x-y from fun _ _ _ => by omega]

end Sweeper.Memory
#print axioms Sweeper.Memory.earlyLink
#print axioms Sweeper.Memory.lastFailure
