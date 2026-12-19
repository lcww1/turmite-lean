import Suffix
import PackedHex
namespace TurmiteLean.Highways.Short.Scan
open Memory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

structure Point where
  i : Nat
  d : Nat
  a : Nat
  deriving DecidableEq

def label (a i : Nat) := (a >>> (3*i))%8
def put (a i c : Nat) := a - (label a i <<< (3*i)) + (c <<< (3*i))
def rotate (d : Nat) (r : Rotor) := (d + match r with | .left => 3 | .right => 1)%4
def offset (i d : Nat) := if d==0 then i+1 else if d==1 then i+128 else if d==2 then i-1 else i-128

def steps (w : Word) (s : Nat) : Nat → Nat → Nat → Nat → Nat → Option Point
  | 0,_,i,d,a => some ⟨i,d,a⟩
  | n+1,t,i,d,a =>
    if i<128 || i>=16256 || i%128==0 || i%128==127 then none
    else
      let c := label a i
      let h := rotate d (letter w c)
      if s.testBit t == decide (2≤h) then
        steps w s n (t+1) (offset i h) h (put a i ((c+1)%w.turns.length))
      else none

def check (w : Word) (s t n : Nat) (p q : Point) :=
  decide (steps w s n t p.i p.d p.a=some q)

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



theorem read_put (a i j v : Nat) (hv : v<8) :
    label (put a i v) j=if j=i then v else label a j := by
  let c := label a i
  have pos : 0<8^i := Nat.pow_pos (by decide)
  have e : a/8^i%8=c := by simp [c,label,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  have lc : c<8 := Nat.mod_lt _ (by decide)
  have lower : 8^i*c≤a := Nat.mul_comm c (8^i) ▸ (Nat.le_div_iff_mul_le pos).mp (e ▸ Nat.mod_le (a/8^i) 8 : c≤a/8^i)
  let b := a-8^i*c
  have plus : b+8^i*c=a := Nat.sub_add_cancel lower
  have low : label b i=0 := by
    rw [← plus,Nat.add_mul_div_left _ _ pos] at e
    simp only [label,Nat.shiftRight_eq_div_pow,Nat.pow_mul,show 2^3=8 by decide]
    omega
  have z := add_label b i j c (by omega)
  rw [plus] at z
  have eq : put a i v=b+8^i*v := by
    simp only [put, Nat.shiftLeft_eq, Nat.pow_mul, show 2^3=8 by decide,b,c]
    rw [Nat.mul_comm (label a i),Nat.mul_comm v]
  rw [eq,add_label b i j v (by omega),low,Nat.zero_add]
  split
  · rfl
  · simp_all

def place (i : Nat) : Cell := (↑(i/128)-64,↑(i%128)-64)
def heading (d : Nat) : Side := if d=0 then .north else if d=1 then .east else if d=2 then .south else .west
def inside (z : Cell) : Prop := -64≤z.1 ∧ z.1<64 ∧ -64≤z.2 ∧ z.2<64
instance (z : Cell) : Decidable (inside z) := by unfold inside; infer_instance
def slot (z : Cell) := (z.1+64).toNat*128+(z.2+64).toNat
def paint (a : Nat) (z : Cell) := if inside z then label a (slot z) else 0
def unpack (p : Point) : State := ⟨place p.i,heading p.d,paint p.a⟩



theorem ink_put (a i v : Nat) (hi : i<16384) (hv : v<8) :
    paint (put a i v) = fun z => if z=place i then v else paint a z := by
  funext z
  by_cases hz : inside z
  · have iff : slot z=i ↔ z=place i := by
      unfold inside at hz
      simp only [slot,place,Prod.ext_iff]
      omega
    simp [paint,hz,read_put a i _ v hv,iff]
  · have ne : z≠place i := by
      intro e; apply hz; rw [e]; unfold inside place; dsimp; omega
    simp [paint,ne,hz]

theorem next_place (i d : Nat) (lo : 128≤i) (l : 0<i%128) (r : i%128<127) :
    place (offset i d)=neighbour (place i) (heading d) := by
  simp only [offset,beq_iff_eq,heading]
  by_cases h : d=0 <;> by_cases k : d=1 <;> by_cases l : d=2 <;> simp only [h,k,l,ite_true,ite_false] <;> simp [place,neighbour,Prod.ext_iff] <;> omega



theorem compass (d : Nat) (hd : d<4) (r : Rotor) :
    heading (rotate d r)=Parity.turn r (heading d) := by
  have h : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> cases r <;> rfl

theorem bit (d : Nat) (hd : d<4) :
    (match heading d with | .north | .east => false | .south | .west => true) = decide (2≤d) := by
  have h : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> rfl

structure At (w : Word) (s t : Nat) (p : Point) : Prop where
  pos : walk w blank t=unpack p
  hd : p.d<4
  edge : ∀ j, j<t → sign w j = s.testBit j

def start : Point := ⟨8256,0,0⟩
theorem initial (w : Word) (s : Nat) : At w s 0 start := by
  refine ⟨?_,by decide,by intro j h;omega⟩
  have zero : paint 0=fun _=>0 := by funext z; simp [paint,label,Nat.shiftRight_eq_div_pow]
  rw [start,unpack,zero];rfl

theorem sound {w s t n p q} (small : w.turns.length ≤ 8)
    (test : check w s t n p q=true) (prev : At w s t p) : At w s (t+n) q := by
  unfold check at test
  have a := of_decide_eq_true test
  clear test
  induction n generalizing p t with
  | zero =>
    cases p
    simp [steps] at a
    subst q;exact prev
  | succ n ih =>
    obtain ⟨i,d,u⟩ := p
    obtain ⟨hs,hd,trace⟩ := prev
    simp only [steps,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at a
    split at a
    · contradiction
    rename_i guard
    split at a
    case isFalse => contradiction
    rename_i ok
    let h := rotate d (letter w (label u i))
    have lt : h<4 := Nat.mod_lt _ (by decide)
    let v := (label u i + 1)%w.turns.length
    have hv : v<8 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (List.length_pos_iff.mpr w.nonempty)) small
    rw [show t+(n+1)=t+1+n by omega]
    refine ih (p:=⟨offset i h,h,put u i v⟩) ?_ a
    have read : paint u (place i)=label u i := by
      have b : inside (place i) := by unfold inside place; dsimp; omega
      simp [paint,b,show slot (place i)=i by unfold slot place; dsimp; omega]
    have turn : heading h=Parity.turn (letter w (label u i)) (heading d) := compass _ hd _
    have eq : walk w blank (t+1)=unpack ⟨offset i h,h,put u i v⟩ := by
      rw [walk,hs]
      simp only [step,State.read,unpack,read,letter] at turn ⊢
      rw [← turn,ink_put u i v (by omega) hv,next_place i h (by omega) (by omega) (by omega)]
    refine ⟨eq,lt,?_⟩
    intro j hj
    by_cases e : j=t
    · subst j
      unfold sign Memory.dir
      rw [eq]
      exact (bit h lt).trans ok.symm
    exact trace j (by omega)

-- Each candidate bit represents an earlier starting index. Successive
-- intersections keep exactly those whose signs agree with the target.
def pool (s q : Nat) : Nat → Nat
  | 0 => 2^q-1
  | k+1 =>
    let mask := s >>> k
    pool s q k &&& (if s.testBit (q+k) then mask else mask ^^^ (2^q-1))

theorem survives {s q i : Nat} (hi : i<q) (k : Nat)
    (matchAll : ∀ j, j<k → s.testBit (q+j)=s.testBit (i+j)) :
    (pool s q k).testBit i=true := by
  induction k with
  | zero => simp [pool,Nat.testBit_two_pow_sub_one,hi]
  | succ k ih =>
    simp only [pool,Nat.testBit_and,ih (fun j hj => matchAll j (by omega)),Bool.true_and]
    rw [matchAll k (by omega)]
    split <;> simp_all [Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Nat.add_comm k i]

theorem bound {s q k w p} (path : At w s (q+k) p) (test : pool s q k=0) :
    Unique w (q+k) k q := by
  intro d hd hq _ e
  have h := survives (s:=s) (q:=q) (i:=q-d) (by omega) k (by
    intro j hj
    have a := e j hj
    rw [Nat.add_sub_cancel,path.edge _ (by omega),path.edge _ (by omega)] at a
    exact a)
  simp [test] at h

end TurmiteLean.Highways.Short.Scan
