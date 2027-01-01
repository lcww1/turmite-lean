import TurmiteLean.Highways.FaceParity.Mirror

/- Combine Josh Miller's room cuts (homing-ants, SHORT-PROOF.md §3)
   with the entry reserve in Welsh's face-parity study. East/north
   coordinates. Counts use pre-move rooms, hits include the endpoint. -/
namespace TurmiteLean.Highways.FaceParity.LocalDecay
open TurmiteLean TurmiteLean.Highways Credit
variable {w v : Word}

def rad (z : Cell) := max z.1.natAbs z.2.natAbs
def reach (z : Cell) := max (rad z) (rad (z.1+1,z.2+1))

theorem near (s : State) :
    rad (room s) ≤ reach s.cell ∧ rad (other s) ≤ reach s.cell ∧
    reach s.cell ≤ rad (room s) + 1 := by
  unfold room other reach rad
  cases s.heading <;> simp [face, Side.opposite] <;> omega

def tick (k : Nat) (s : State) := if k ≤ rad (room s) then 1 else 0
def time (w : Word) (k : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => time w k t + tick k (orbit w t)
def held (m : Nat → Bool) (k : Nat) (s : State) :=
  if k ≤ rad (room s) then reserve m s else 0

variable (p : Plan w)
-- A crossing alone pays the new reserve, even when the old one is ignored.
theorem entry (s : State) (vld : s.read < w.turns.length) (ok : OK p.mark s)
    (a : act w s.read = .right) :
    reserve p.mark (step w s) ≤ cost (act w s.read) (p.mark s.read) := by
  rw [a]
  cases c : p.mark s.read
  · exact (bounds _ _).2
  · change reserve _ _ ≤ 3
    unfold reserve
    split
    · decide
    · next ha =>
      have hm := someMark (preserve p s vld ok) ha
      have hx : b p.mark (step w s) (L (L (L (step w s).heading))) = false := by
        unfold b
        rw [lastPort s a,crossMark p s vld a]
        exact congrArg Bool.not c
      unfold distance
      split <;> try decide
      split <;> try decide
      split <;> simp_all

theorem one (k : Nat) (s : State) (vld : s.read < w.turns.length) (ok : OK p.mark s) :
    tick (k+1) s + held p.mark (k+1) (step w s) ≤ held p.mark (k+1) s +
      (if k+1 ≤ reach s.cell then cost (act w s.read) (p.mark s.read) else 0) := by
  obtain ⟨h₁,h₂,_⟩ := near s
  unfold tick held
  by_cases inside : k+1 ≤ rad (room s)
  · have away : room s ≠ (0,0) := by
      intro e
      rw [e] at inside
      simp [rad] at inside
    have loc := localTime p s vld ok
    simp only [home,flag,away,ite_false] at loc
    simp only [inside, Nat.le_trans inside h₁, ite_true]
    split <;> omega
  · simp only [inside,ite_false,Nat.zero_add]
    split
    · next enters =>
      rw [moved] at enters
      cases a : act w s.read with
      | left => simp [a,inside] at enters
      | right =>
        simp only [a,reduceCtorEq,ite_false] at enters
        simp only [Nat.le_trans enters h₂,ite_true]
        simpa [a] using entry p s vld ok a
    · omega

structure Ratio (p : Plan w) (a d : Nat) where
  lt : a < d
  money : Nat → Nat
  zero : money 0 = 0
  price : ∀ i : Fin w.turns.length,
    d * cost (act w i) (p.mark i) + money ((i.val+1)%w.turns.length) ≤ a + money i

variable {p} {a d : Nat} (r : Ratio p a d)
def bankAt (k : Nat) (s : State) (z : Cell) :=
  if k+1 ≤ reach z then r.money (s.symbols z) else 0

theorem account (k t : Nat) (qs : List Cell) (nd : qs.Nodup) :
    d * (time w (k+1) t + held p.mark (k+1) (orbit w t)) +
      total (bankAt r k (orbit w t)) qs ≤ a * time w k t := by
  induction t generalizing qs with
  | zero =>
    have h : total (bankAt r k blank) qs = 0 := by
      clear nd
      induction qs <;> simp_all [total,bankAt,blank,r.zero]
    simp [time,orbit,held,room,blank,face,rad] at h ⊢
    exact h
  | succ t ih =>
    let s := orbit w t
    have vld : s.read < w.turns.length := orbit_symbol_lt w t _
    have loc := Nat.mul_le_mul_left d (one p k s vld (invariant p t))
    simp only [Nat.mul_add] at loc
    suffices go : ∀ xs : List Cell, xs.Nodup → s.cell ∈ xs →
        d * (time w (k+1) (t+1) + held p.mark (k+1) (orbit w (t+1))) +
        total (bankAt r k (orbit w (t+1))) xs ≤ a * time w k (t+1) by
      by_cases m : s.cell ∈ qs
      · exact go qs nd m
      · have e := go (s.cell::qs) (List.nodup_cons.mpr ⟨m,nd⟩) (by simp)
        simp only [total,List.map_cons,List.sum_cons] at e ⊢
        omega
    intro xs n mem
    have prev := ih xs n
    have rep := Credit.replace (bankAt r k s) (bankAt r k (step w s)) s.cell
      (by intro y hy; simp [bankAt,step,hy]) xs n
    simp only [mem,ite_true] at rep
    have pay : d * (if k+1 ≤ reach s.cell then cost (act w s.read) (p.mark s.read) else 0) +
        bankAt r k (step w s) s.cell ≤ a * tick k s + bankAt r k s s.cell := by
      by_cases h : k+1 ≤ reach s.cell
      · have far : k ≤ rad (room s) := by have := (near s).2.2; omega
        simp only [bankAt,h,ite_true,tick,far,Nat.mul_one]
        have change : (step w s).symbols s.cell = (s.read+1)%w.turns.length := by simp [step]
        rw [change]
        exact r.price ⟨s.read,vld⟩
      · simp [bankAt,h]
    rw [time,time,orbit]
    unfold s at *
    simp only [Nat.mul_add] at prev ⊢
    omega

include r in
theorem layer (k t : Nat) :
    d * (time w (k+1) t + held p.mark (k+1) (orbit w t)) ≤ a * time w k t := by
  simpa [total] using account r k t [] (by simp)

theorem allTime (t : Nat) : time w 0 t = t := by
  induction t <;> simp_all [time,tick]

include r in
theorem decay (k t : Nat) : d^k * time w k t ≤ a^k * t := by
  induction k with
  | zero => simp [allTime]
  | succ k ih =>
    have h := layer r k t
    have h' : d * time w (k+1) t ≤ a * time w k t := by rw [Nat.mul_add] at h; omega
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
    calc
      _ ≤ d^k * (a * time w k t) := Nat.mul_le_mul_left _ h'
      _ = a * (d^k * time w k t) := Nat.mul_left_comm _ _ _
      _ ≤ a * (a^k * t) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm a (a^k)]

-- Includes a first hit made by the very last step.
include r in
theorem hitBound (k t : Nat) (h : k ≤ rad (room (orbit w t))) :
    d^k ≤ a^k * t + (if k = 0 then 1 else 0) := by
  cases k with
  | zero => simp
  | succ k =>
    have away : room (orbit w t) ≠ (0,0) := by
      intro e
      simp [e,rad] at h
    have lo := (bounds p.mark (orbit w t)).1
    simp only [home,flag,away,ite_false] at lo
    have z := layer r k t
    simp only [held,h,ite_true] at z
    have hd : d ≤ a * time w k t := Nat.le_trans (by
      simpa using Nat.mul_le_mul_left d (show 1 ≤ time w (k+1) t + reserve p.mark (orbit w t) by omega)) z
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_zero,Nat.pow_succ]
    calc
      _ ≤ d^k * (a * time w k t) := Nat.mul_le_mul_left _ hd
      _ = a * (d^k * time w k t) := Nat.mul_left_comm _ _ _
      _ ≤ a * (a^k * t) := Nat.mul_le_mul_left _ (decay r k t)
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm a (a^k)]

def rightRoom (v : Word) (t : Nat) := rightFace (orbit v t).cell (orbit v t).heading
def rightTime (v : Word) (k : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => rightTime v k t + if k ≤ rad (rightRoom v t) then 1 else 0

theorem mirrors (g : Swapped w v) (t : Nat) :
    rad (rightRoom v t) = rad (room (orbit w t)) := by
  simp [rightRoom,corresponding g,mirror,rad]

theorem counts (g : Swapped w v) (k t : Nat) : rightTime v k t = time w k t := by
  induction t <;> simp_all [rightTime,time,tick,mirrors g]

theorem splitTime (w : Word) (t : Nat) : time w 1 t + visits w t = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [time,visits]
    have part : tick 1 (orbit w t) + home (orbit w t) = 1 := by
      unfold tick home flag rad
      simp only [Prod.ext_iff]
      split <;> split <;> omega
    omega

def Result (w v : Word) (a d : Nat) : Prop :=
  a < d ∧ ∀ t k : Nat,
    (d-a) * t ≤ d * visits w t ∧ (d-a) * t ≤ d * rightVisits v t ∧
    d^k * time w k t ≤ a^k * t ∧ d^k * rightTime v k t ≤ a^k * t ∧
    (∀ u ≤ t, 0 < k → k ≤ rad (room (orbit w u)) → d^k ≤ a^k * t) ∧
    (∀ u ≤ t, 0 < k → k ≤ rad (rightRoom v u) → d^k ≤ a^k * t)

include r in
theorem both (g : Swapped w v) : Result w v a d := by
  refine ⟨r.lt, fun t k => ?_⟩
  have freq : (d-a) * t ≤ d * visits w t := by
    have z := decay r 1 t
    rw [Nat.pow_one,Nat.pow_one] at z
    have e := congrArg (fun x => d * x) (splitTime w t)
    rw [Nat.mul_add] at e
    rw [Nat.sub_mul]
    omega
  rw [sameCount g,counts g]
  refine ⟨freq,freq,decay r k t,decay r k t,?_⟩
  have bound (u : Nat) (ut : u ≤ t) (hk : 0 < k) (h : k ≤ rad (room (orbit w u))) :
      d^k ≤ a^k * t := by
    have e := hitBound r k u h
    simp only [Nat.ne_of_gt hk,ite_false,Nat.add_zero] at e
    exact Nat.le_trans e (Nat.mul_le_mul_left _ ut)
  exact ⟨bound,fun u ut hk h => bound u ut hk (by rwa [← mirrors g])⟩



/-- The prefix test works for arbitrary length. Internally a right turn
    crosses the left face. Read the other orientation by reflection. -/
def parity (w : Word) : Nat → Bool
  | 0 => false
  | i+1 => if act w i = .left then parity w i else !(parity w i)

def spent (w : Word) : Nat → Nat
  | 0 => 0
  | i+1 => spent w i + cost (act w i) (parity w i)

def Pass (w : Word) (a d : Nat) : Prop :=
  a < d ∧ parity w w.turns.length = false ∧
    ∀ i : Fin w.turns.length, d * spent w (i.val+1) ≤ a * (i.val+1)

instance (w : Word) (a d : Nat) : Decidable (Pass w a d) := by
  unfold Pass
  infer_instance

def credit (w : Word) (a d i : Nat) := a*i - d * spent w i

theorem paid (h : Pass w a d) (i : Fin w.turns.length) :
    d * cost (act w i) (parity w i) + credit w a d ((i.val+1)%w.turns.length)
      ≤ a + credit w a d i := by
  have hx := h.2.2 i
  simp only [spent,Nat.mul_succ,Nat.mul_add] at hx
  have bound : credit w a d ((i.val+1)%w.turns.length) ≤ credit w a d (i.val+1) := by
    by_cases e : i.val+1 = w.turns.length
    · rw [e,Nat.mod_self]
      simp [credit,spent]
    · exact Nat.le_of_eq (congrArg (credit w a d) (Nat.mod_eq_of_lt (by omega)))
  unfold credit at *
  simp only [spent,Nat.mul_succ,Nat.mul_add] at bound
  omega

def plan (h : Pass w a d) : Plan w where
  rate := d
  mark := parity w
  bank := credit w a d
  start := rfl
  zero := by simp [credit,spent]
  flip := by
    intro i
    change parity w _ = _
    by_cases e : i.val+1 = w.turns.length
    · rw [e,Nat.mod_self]
      have f := h.2.1
      rw [← e,parity] at f
      exact f.symm
    · rw [Nat.mod_eq_of_lt (by omega),parity]
  price := by
    intro i
    have := paid h i
    have := h.1
    omega

def ratio (h : Pass w a d) : Ratio (plan h) a d where
  lt := h.1
  money := credit w a d
  zero := by simp [credit,spent]
  price := paid h

theorem ofPass (h : Pass w a d) (g : Swapped w v) : Result w v a d :=
  both (ratio h) g

end TurmiteLean.Highways.FaceParity.LocalDecay
