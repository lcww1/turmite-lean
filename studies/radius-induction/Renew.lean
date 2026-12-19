import Supply

/-! Count the actual writes required by the future, not the visible paint.
A site may be both consumed and supplied in the same interval. -/
namespace TurmiteLean.Highways.Radius
open Memory

variable {w : Word} {s : State} {a b c i j : Nat} {z : Cell}

def Hit (w : Word) (s : State) (a b : Nat) (z : Cell) : Prop :=
  ∃ i, a ≤ i ∧ i < b ∧ pos w s i = z

def Used (w : Word) (s : State) (a b : Nat) (z : Cell) : Prop :=
  Reused w s a z ∧ Hit w s a b z

def Made (w : Word) (s : State) (a b : Nat) (z : Cell) : Prop :=
  Reused w s b z ∧ Hit w s a b z

theorem carry (le : a≤b) (avoid : ¬Hit w s a b z) :
    Reused w s a z ↔ Reused w s b z := by
  have e := untouched (w:=w) (s:=s) (z:=z) le
    (fun t u v h => avoid ⟨t,u,v,h⟩)
  unfold Reused
  rw [e]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨t,lo,eq⟩
    exact ⟨t,Nat.le_of_not_gt (fun hi => avoid ⟨t,lo,hi,eq⟩),eq⟩
  · rintro ⟨t,lo,eq⟩
    exact ⟨t,by omega,eq⟩

/-- A charge to z is exactly a nonzero first contact within [a,b). -/
theorem used_iff : Used w s a b z ↔
    ∃ i, a≤i ∧ i<b ∧ pos w s i=z ∧ old w s i≠0 ∧ ¬Hit w s a i z := by
  constructor
  · rintro ⟨r,t,l,h,e⟩
    obtain ⟨i,lo,eq,k,n⟩ := r.first
    have hi : i≤t := Nat.le_of_not_gt (fun g => n t l g e)
    refine ⟨i,lo,by omega,eq,by rw [k]; exact r.1,?_⟩
    rintro ⟨j,u,v,f⟩
    exact n _ u v f
  · rintro ⟨i,l,h,e,nz,none⟩
    have x := untouched (w:=w) (s:=s) (z:=z) l
      (fun k u v g => none ⟨k,u,v,g⟩)
    change ink w s i (pos w s i) ≠ 0 at nz
    rw [e,x] at nz
    exact ⟨⟨nz,i,l,e⟩,i,l,h,e⟩

/-- The last departure in the interval supplies the next read.
A new write to the same site counts even if the phase happens to match. -/
theorem made_iff : Made w s a b z ↔
    ∃ v j, a≤v ∧ v<b ∧ b≤j ∧ pos w s v=z ∧ pos w s j=z ∧ old w s j≠0 ∧
      ¬Hit w s (v+1) j z := by
  constructor
  · rintro ⟨r,t,l,h,e⟩
    obtain ⟨j,lo,eq,k,n⟩ := r.first
    obtain ⟨d,⟨v,dist,lv,hv,ev⟩,m⟩ := exists_least_nat
      (fun d => ∃ v, b-v=d ∧ a≤v ∧ v<b ∧ pos w s v=z) ⟨b-t,t,rfl,l,h,e⟩
    refine ⟨v,j,lv,hv,lo,ev,eq,by rw [k]; exact r.1,?_⟩
    rintro ⟨i,u,p,f⟩
    by_cases hi : i<b
    · exact m (b-i) (by omega) ⟨i,rfl,by omega,hi,f⟩
    exact n i (by omega) p f
  · rintro ⟨v,j,l,h,lo,ev,ej,nz,skip⟩
    have x := untouched (w:=w) (s:=s) (z:=z) lo
      (fun k u p f => skip ⟨k,by omega,p,f⟩)
    change ink w s j (pos w s j) ≠ 0 at nz
    rw [ej,x] at nz
    exact ⟨⟨nz,j,lo,ej⟩,v,l,h,ev⟩

/-- Use a common list of cells for a finite comparison. The accounting
holds for every list, so one may use a duplicate-free bounding box. -/
noncomputable def tally (P : Cell → Prop) (xs : List Cell) : Nat := by
  classical
  exact xs.countP (fun z => decide (P z))

theorem tally_cons (P : Cell → Prop) (x : Cell) (xs : List Cell) [Decidable (P x)] :
    tally P (x::xs) = tally P xs + if P x then 1 else 0 := by
  classical
  by_cases h : P x <;> simp [tally,h]

variable (w : Word) (s : State) (xs : List Cell)

noncomputable def stock (a : Nat) := tally (Reused w s a) xs
noncomputable def spent (a b : Nat) := tally (Used w s a b) xs
noncomputable def supplied (a b : Nat) := tally (Made w s a b) xs

theorem balance (le : a≤b) :
    stock w s xs b + spent w s xs a b =
    stock w s xs a + supplied w s xs a b := by
  classical
  unfold stock spent supplied
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [tally_cons,tally_cons,tally_cons,tally_cons]
    by_cases u : Hit w s a b x
    · simp only [Used,Made,u,and_true]
      omega
    · simp only [Used,Made,u,and_false,ite_false,carry le u]
      omega

theorem spent_mono (le : b≤c) :
    spent w s xs a b ≤ spent w s xs a c := by
  classical
  unfold spent
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [tally_cons,tally_cons]
    apply Nat.add_le_add ih
    split
    next h =>
      obtain ⟨r,t,l,m,e⟩ := h
      rw [ite_eq_left (show Used w s a c x from ⟨r,t,l,by omega,e⟩)];omega
    next => omega


/-- A write cannot survive seven complete advances. Any site in the
later active set has been visited inside this block, and every site
in the earlier active set has been used by its end. -/
theorem seven_turnover {d : Side} {h : Int} {a b N : Nat} {w : Word} {s : State}
    (q : Quiet w s 7 N) (lo : N≤a) (p : FinalCross w s d h a)
    (v : FinalCross w s d (h+7) b) (z : Cell) :
    (Reused w s (a+1) z → Used w s (a+1) (b+1) z) ∧
    (Reused w s (b+1) z → Made w s (a+1) (b+1) z) := by
  have le := p.ordered v (by omega)
  have hit (r : Reused w s (b+1) z) : Hit w s (a+1) (b+1) z := by
    obtain ⟨j,l,e⟩ := r.2
    have front := v.stays j l
    rw [e] at front
    obtain ⟨f,_,_,u,l,k,_w,e,_⟩ := supply_fence q p v lo (by omega) r front front
    exact ⟨f,u,by omega,e⟩
  refine ⟨fun r => ⟨r,?_⟩, fun r => ⟨r,hit r⟩⟩
  exact Classical.byContradiction fun n => n (hit ((carry (by omega) n).mp r))

end TurmiteLean.Highways.Radius
