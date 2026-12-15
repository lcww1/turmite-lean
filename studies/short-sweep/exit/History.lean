import Runway

/-!
# Counting visited sites with the terminal head included

A departure is fresh exactly when the departed site has never appeared
before. Charging departure t counts the position reached after t moves.
-/
namespace TurmiteLean.Highways.Reserve

def Territory (n : Nat) (z : Cell) := ∃ i,i≤n ∧ (orbit word i).cell=z
def Area (n : Nat) := fresh launch (n+1)
def HasSize (P : Cell → Prop) (n : Nat) :=
  ∃ xs : List Cell,xs.Nodup ∧ xs.length=n ∧ ∀ z,z∈xs ↔ P z

theorem seen_step (s : Walk) (z : Cell) :
    (act s).prior z=true ↔ z=s.head.cell ∨ s.prior z=true := by
  simp [act]

theorem support_step (s : Walk) {n : Nat} (h : HasSize (fun z => s.prior z=true) n) :
    HasSize (fun z => (act s).prior z=true) (n+charge s) := by
  obtain ⟨xs,unique,len,prior⟩:=h
  by_cases was : s.prior s.head.cell=true
  · refine ⟨xs,unique,by simp [charge,was,len],?_⟩
    intro z
    simp only [prior,seen_step]
    constructor
    · exact Or.inr
    · rintro (rfl|hz)
      · exact was
      · exact hz
  · refine ⟨s.head.cell::xs,List.nodup_cons.mpr ⟨?_,unique⟩,?_,?_⟩
    · simpa only [prior] using was
    · simp [charge,was,len]
    · intro z
      simp only [List.mem_cons,prior,seen_step]

theorem support_run (n : Nat) :
    HasSize (fun z => (run launch n).prior z=true) (fresh launch n) := by
  induction n with
  | zero => exact ⟨[],by simp,rfl,by simp [run,launch]⟩
  | succ n ih =>
    rw [run_next,fresh_next]
    exact support_step _ ih

theorem departure_history (n : Nat) (z : Cell) :
    (run launch n).prior z=true ↔ ∃ i,i<n ∧ (orbit word i).cell=z := by
  induction n with
  | zero => simp [run,launch]
  | succ n ih =>
    rw [run_next,seen_step,blank_project,ih]
    constructor
    · rintro (e|⟨i,hi,he⟩)
      · exact ⟨n,by omega,e.symm⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      by_cases e : i=n
      · exact Or.inl (by rw [←e,he])
      · exact Or.inr ⟨i,by omega,he⟩

theorem area_cardinality (t : Nat) : HasSize (Territory t) (Area t) := by
  obtain ⟨xs,nd,len,prior⟩:=support_run (t+1)
  refine ⟨xs,nd,len,?_⟩
  intro z
  simp only [prior,departure_history,Nat.lt_succ_iff,Territory]

theorem Lap.history {P : Cell → Prop} {ref : Walk} (a : Lap P ref)
    {T : Nat} (hit : Aligned P ref (run launch T) 0)
    (t : Nat) : Area (T+t+1580)=Area (T+t)+196 := by
  unfold Area
  rw [show T+t+1580+1=T+((t+1)+1580) by omega,show T+t+1=T+(t+1) by omega,
    fresh_add,fresh_add launch T (t+1),a.area hit,Nat.add_assoc]

theorem Lap.history_repeated {P : Cell → Prop} {ref : Walk} (a : Lap P ref)
    {T : Nat} (hit : Aligned P ref (run launch T) 0)
    (k : Nat) : Area (T+1580*k)=Area T+196*k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,a.history hit,ih,Nat.mul_succ,Nat.add_assoc]

end TurmiteLean.Highways.Reserve
#print axioms TurmiteLean.Highways.Reserve.area_cardinality
#print axioms TurmiteLean.Highways.Reserve.Lap.history
