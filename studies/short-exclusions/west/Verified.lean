import Move

/- The finite tape is a proposal. The guarded transition refines WordWalker.step
on the entire square lattice. A failed guard cannot prove a transition. -/
namespace TurmiteLean.Highways.GrowingStrips.West

theorem add_label (a i j v : Nat) (h : label a i + v < 8) :
    label (a+8^i*v) j=if j=i then label a i+v else label a j := by
  simp only [label,Nat.shiftRight_eq_div_pow,Nat.pow_mul,show 2^3=8 by decide] at *
  induction i generalizing j a with
  | zero =>
    simp at h
    cases j with
    | zero => simp; omega
    | succ j =>
      simp only [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',←Nat.div_div_eq_div_mul,Nat.succ_ne_zero,ite_false]
      rw [show (a+v)/8=a/8 by omega]
  | succ i ih =>
    rw [Nat.pow_succ',←Nat.div_div_eq_div_mul] at h
    cases j with
    | zero => simp [Nat.pow_succ',Nat.mul_assoc]
    | succ j =>
      simp only [Nat.pow_succ',←Nat.div_div_eq_div_mul,Nat.succ.injEq,Nat.mul_assoc]
      rw [Nat.add_mul_div_left _ _ (by omega),ih _ _ h]

theorem inc_label (a i j : Nat) :
    label (inc a i) j=if j=i then (label a i+1)%8 else label a j := by
  have lt : label a i < 8 := Nat.mod_lt _ (by decide)
  simp only [inc, Nat.shiftLeft_eq, Nat.pow_mul, show 2^3=8 by decide, beq_iff_eq]
  split
  · rename_i eq
    have pos : 0<8^i := Nat.pow_pos (by decide)
    have e : a/8^i%8=7 := by simpa [label,Nat.shiftRight_eq_div_pow,Nat.pow_mul] using eq
    have lower : 8^i*7≤a := Nat.mul_comm 7 (8^i) ▸ (Nat.le_div_iff_mul_le pos).mp (e ▸ Nat.mod_le (a/8^i) 8 : 7≤a/8^i)
    let b := a-8^i*7
    have plus : b+8^i*7=a := Nat.sub_add_cancel lower
    have low : label b i=0 := by
      rw [← plus,Nat.add_mul_div_left _ _ pos] at e
      simp only [label,Nat.shiftRight_eq_div_pow,Nat.pow_mul,show 2^3=8 by decide]
      omega
    have z := add_label b i j 7 (by omega)
    rw [plus] at z
    rw [Nat.mul_comm 7]
    change label b j=_
    split
    · subst j; rw [low,eq]
    · simp_all
  · rw [Nat.one_mul,← Nat.mul_one (8^i),add_label a i j 1 (by omega),Nat.mod_eq_of_lt (by omega : label a i+1<8)]

def place (i : Nat) : Cell := (↑(i/320)-180,↑(i%320)-140)
def dir (d : Nat) : Side := if d=0 then .north else if d=1 then .east else if d=2 then .south else .west
def inside (z : Cell) : Prop := -180≤z.1 ∧ z.1<135 ∧ -140≤z.2 ∧ z.2<180
instance (z : Cell) : Decidable (inside z) := by unfold inside; infer_instance
def slot (z : Cell) := (z.1+180).toNat*320+(z.2+140).toNat
def paint (a : Nat) (z : Cell) := if inside z then label a (slot z) else 0
def unpack (p : Checkpoint) : State := ⟨place p.i,dir p.d,paint p.tape⟩

theorem ink (a i : Nat) (hi : i<100800) :
    paint (inc a i) = fun z => if z=place i then (label a i+1)%8 else paint a z := by
  funext z
  by_cases hz : inside z
  · have iff : slot z=i ↔ z=place i := by
      unfold inside at hz
      simp only [slot,place,Prod.ext_iff]
      omega
    simp [paint,hz,inc_label,iff]
  · have ne : z≠place i := by
      intro e; apply hz; rw [e]; unfold inside place; dsimp; omega
    simp [paint,ne,hz]

theorem next_place (i d : Nat) (lo : 320≤i) (l : 0<i%320) (r : i%320<319) :
    place (offset i d)=neighbour (place i) (dir d) := by
  simp only [offset,beq_iff_eq,dir]
  by_cases h : d=0 <;> by_cases k : d=1 <;> by_cases l : d=2 <;> simp only [h,k,l,ite_true,ite_false] <;> simp [place,neighbour,Prod.ext_iff] <;> omega

theorem compass : ∀ (d : Fin 4) (c : Fin 8),
    dir (rotate d c)=Parity.turn (word.turns[c.val]?.getD .left) (dir d) := by decide +kernel

theorem sound {n p q} (a : Moves n p q) (hd : p.d<4) (t : Nat)
    (start : orbit word t=unpack p) : orbit word (t+n)=unpack q := by
  unfold Moves at a
  induction n generalizing t p with
  | zero =>
    cases p
    simp [steps] at a
    subst q;exact start
  | succ n ih =>
    obtain ⟨i,d,u⟩ := p
    simp only [steps,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at a
    split at a
    · contradiction
    rename_i guard
    let h := rotate d (label u i)
    rw [show t+(n+1)=t+1+n by omega]
    apply ih (p:=⟨offset i h,h,inc u i⟩) a (Nat.mod_lt _ (by decide))
    have read : paint u (place i)=label u i := by
      have b : inside (place i) := by unfold inside place; dsimp; omega
      simp [paint,b,show slot (place i)=i by unfold slot place; dsimp; omega]
    have comp := compass ⟨d,hd⟩ ⟨label u i,Nat.mod_lt _ (by decide)⟩
    rw [orbit,start]
    simp only [step,State.read,unpack,read,← comp,h,ink u i (by omega),
      next_place i _ (by omega) (by omega) (by omega)]
    rfl

theorem fromBlank {n q} (a : Moves n ⟨57740,0,0⟩ q) : orbit word n=unpack q := by
  have blank_eq : orbit word 0=unpack ⟨57740,0,0⟩ := by
    have zero : paint 0=fun _=>0 := by funext z; simp [paint,label,Nat.shiftRight_eq_div_pow]
    rw [unpack,zero]
    rfl
  simpa using sound a (by decide) 0 blank_eq
end TurmiteLean.Highways.GrowingStrips.West
