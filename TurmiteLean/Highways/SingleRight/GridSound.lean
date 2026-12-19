import TurmiteLean.Highways.SingleRight.Sweep

/-! The grid machine computes the original unbounded orbit, including its clock. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine

open Compression
local notation "L" => Parity.turnLeft

variable {m o : Nat} {z : Grid} {h : Side} {v : Four} {f : Tape}

def Valid (m o : Nat) (z : Grid) := ∀ p, dist m o z p ≤ m+1

theorem start_valid (m o : Nat) : Valid m o (start o) := by
  intro p
  have e (i : Nat) : read m 0 i = m := by
    unfold read digit
    change ((0 >>> (12*i)) % 4096) ^^^ m = m
    rw [Nat.shiftRight_eq_div_pow,Nat.zero_div,Nat.zero_mod,Nat.zero_xor]
  have rows (j : Int) : row (start o) j = 0 := by simp [row,start,stack]
  simp only [dist,rows,e,ite_self]; omega

theorem distances (m o : Nat) (z : Grid) :
    let p := corner z o
    let r := corners m z
    dist m o z (p .north) = r.a ∧ dist m o z (p .west) = r.b ∧
    dist m o z (p .south) = r.c ∧ dist m o z (p .east) = r.d := by
  have x0 : (z.x : Int) - o - 1 + o + 1 = z.x := by omega
  have x1 : (z.x : Int) - o - 1 + 1 + o + 1 = (↑(z.x+1) : Int) := by omega
  simp only [dist,corner,x0,x1,corners]
  have y : z.y+1-z.y = 1 := by omega
  simp [row,y,show ¬(z.x : Int)+1 < 0 by omega,show ¬(z.x : Int) < 0 by omega]

def view (m : Nat) (z : Grid) := order z.h (corners m z)

theorem ordered (m o : Nat) (z : Grid) (h : Side) :
    let p := corner z o
    let r := order h (corners m z)
    dist m o z (p h) = r.a ∧ dist m o z (p (L h)) = r.b ∧
    dist m o z (p (L (L h))) = r.c ∧ dist m o z (p (L (L (L h)))) = r.d := by
  obtain ⟨a,b,c,d⟩ := distances m o z
  cases h <;> simp only [Parity.turnLeft,order,a,b,c,d,and_true]

theorem view_bound (u : Valid m o z) : (view m z).bound m := by
  obtain ⟨a,b,c,d⟩ := ordered m o z z.h
  unfold Four.bound view
  rw [← a,← b,← c,← d]
  exact ⟨u _,u _,u _,u _⟩

theorem beginAt (m o : Nat) (z : Grid) : At m o z 0 z.h (view m z) := by
  obtain ⟨a,b,c,d⟩ := ordered m o z z.h
  exact ⟨(decode m o z).symbols,⟨congrArg (colour m) a,congrArg (colour m) b,
    congrArg (colour m) c,congrArg (colour m) d,fun _ _ => rfl⟩,rfl⟩

theorem Local.unique {g : Tape} (a : Local m o z h v f) (b : Local m o z h v g) : f = g := by
  funext p
  by_cases t : ∀ e, p ≠ corner z o e
  · exact (a.rest p t).trans (b.rest p t).symm
  obtain ⟨e,eq⟩ := Classical.not_forall.mp t
  have eq' := Classical.not_not.mp eq
  subst p
  have aa := a.a.trans b.a.symm
  have bb := a.b.trans b.b.symm
  have cc := a.c.trans b.c.symm
  have dd := a.d.trans b.d.symm
  cases e <;> cases h <;> first | exact aa | exact bb | exact cc | exact dd

private theorem unorderBound (h : Side) (b : v.bound m) :
    (unorder h v).bound m := by
  cases h <;> simp only [Four.bound,unorder] at * <;> omega

variable {r : Result}

theorem placed (z : Grid) (hm : m+1 < 4096) (b : r.vals.bound m) :
    order z.h (corners m (place m z r)) = r.vals := by
  let w := unorder z.h r.vals
  obtain ⟨wa,wb,wc,wd⟩ := unorderBound z.h b
  have hit : corners m (place m z r) = w := by
    change w.a ≤ m+1 at wa
    change w.b ≤ m+1 at wb
    change w.c ≤ m+1 at wc
    change w.d ≤ m+1 at wd
    change Four.mk (read m (write m z.high z.x w.b w.a) (z.x+1))
      (read m (write m z.high z.x w.b w.a) z.x)
      (read m (write m z.low z.x w.c w.d) z.x)
      (read m (write m z.low z.x w.c w.d) (z.x+1)) = w
    simp only [read_write _ _ _ w.b w.a _ (by omega : m < 4096) (by omega) (by omega),
      read_write _ _ _ w.c w.d _ (by omega : m < 4096) (by omega) (by omega),
      Nat.succ_ne_self,↓reduceIte]
  rw [hit]
  unfold w
  cases z.h <;> rfl

theorem untouched (hm : m+1 < 4096) (b : r.vals.bound m) (p : Cell)
    (away : ∀ e, p ≠ corner z o e) :
    dist m o (place m z r) p = dist m o z p := by
  rcases p with ⟨x,y⟩
  have ne := away .north
  have nw := away .west
  have se := away .east
  have sw := away .south
  simp only [corner, Ne,Prod.mk.injEq] at ne nw se sw
  obtain ⟨wa,wb,wc,wd⟩ := unorderBound z.h b
  by_cases hx : x + (o : Int) + 1 < 0
  · simp [dist,hx]
  by_cases hy : y-z.y = 0
  · simp only [dist,place,hx, row,hy, ↓reduceIte, show ¬(0 : Int)<0 by decide]
    rw [read_write _ _ _ _ _ _ (by omega : m < 4096) (by omega) (by omega)]
    split
    · omega
    split
    · omega
    rfl
  by_cases hz : y-z.y = 1
  · simp only [dist,place,hx,row,hz,↓reduceIte, show ¬(1 : Int)<0 by decide,show (1 : Int) ≠ 0 by decide]
    rw [read_write _ _ _ _ _ _ (by omega : m < 4096) (by omega) (by omega)]
    split
    · omega
    split
    · omega
    rfl
  simp only [dist,place,row,hy,hz,↓reduceIte]

theorem placed_local (z : Grid) (o : Nat) (hm : m+1 < 4096) (b : r.vals.bound m) :
    Local m o z z.h r.vals (decode m o (place m z r)).symbols := by
  have h := ordered m o (place m z r) z.h
  dsimp only at h
  rw [placed z hm b] at h
  obtain ⟨a,c,d,e⟩ := h
  exact ⟨congrArg (colour m) a,congrArg (colour m) c,congrArg (colour m) d,
    congrArg (colour m) e,fun p away => congrArg (colour m) (untouched hm b p away)⟩

theorem place_valid (u : Valid m o z) (hm : m+1 < 4096) (b : r.vals.bound m) :
    Valid m o (place m z r) := by
  intro p
  by_cases away : ∀ e, p ≠ corner z o e
  · rw [untouched hm b p away]; exact u p
  obtain ⟨e,eq⟩ := Classical.not_forall.mp away
  have eq' := Classical.not_not.mp eq
  subst p
  have h := ordered m o (place m z r) z.h
  dsimp only at h
  rw [placed z hm b] at h
  obtain ⟨a,c,d,f⟩ := h
  obtain ⟨b₁,b₂,b₃,b₄⟩ := b
  rw [← a] at b₁
  rw [← c] at b₂
  rw [← d] at b₃
  rw [← f] at b₄
  cases hh : z.h <;> rw [hh] at b₁ b₂ b₃ b₄ <;> cases e <;>
    first | exact b₁ | exact b₂ | exact b₃ | exact b₄

private theorem peek (l : List Nat) : stack l 0 = top l := by
  cases l <;> rfl

private theorem tail (l : List Nat) (i : Nat) : stack (pop l) i = stack l (i+1) := by
  cases l <;> simp [pop,stack]

private theorem cons (a : Nat) (l : List Nat) (i : Nat) : stack (a::l) (i+1) = stack l i := rfl

private theorem up (z w : Grid) (lo : w.low = z.high) (hi : w.high = top z.above)
    (dn : w.below = z.low :: z.below) (above : w.above = pop z.above) (j : Int) :
    row w (j-1) = row z j := by
  by_cases neg : j < 0
  · simp only [row,neg,show j-1<0 by omega,↓reduceIte,dn,
      show (-1-(j-1)).toNat = (-1-j).toNat+1 by omega,cons]
  by_cases gt : 2 < j
  · simp only [row,show ¬ j-1<0 by omega,neg,show j-1≠0 by omega,show j-1≠1 by omega,
      show j≠0 by omega,show j≠1 by omega,↓reduceIte,above,tail,show (j-1-2).toNat+1=(j-2).toNat by omega]
  have : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases this with rfl | rfl | rfl
  · change stack w.below 0 = z.low
    rw [dn]; rfl
  · exact lo
  · exact hi.trans (peek _).symm

private theorem down (z w : Grid) (lo : w.low = top z.below) (hi : w.high = z.low)
    (dn : w.below = pop z.below) (above : w.above = z.high :: z.above) (j : Int) :
    row w (j+1) = row z j := by
  by_cases neg : j < -1
  · simp only [row,show j+1<0 by omega,show j<0 by omega,↓reduceIte,dn,tail,
      show (-1-(j+1)).toNat+1 = (-1-j).toNat by omega]
  by_cases gt : 1 < j
  · simp only [row,show ¬ j+1<0 by omega,show ¬j<0 by omega,show j+1≠0 by omega,
      show j+1≠1 by omega,show j≠0 by omega,show j≠1 by omega,↓reduceIte,above,
      show (j+1-2).toNat=(j-2).toNat+1 by omega,cons]
  have : j= -1 ∨ j=0 ∨ j=1 := by omega
  rcases this with rfl | rfl | rfl
  · exact lo.trans (peek _).symm
  · exact hi
  · change stack w.above 0 = z.high
    rw [above]; rfl

theorem hop_row (z : Grid) (y : Int) : row (hop z) (y-(hop z).y) = row z (y-z.y) := by
  cases h : z.h
  all_goals first
    | rw [show y-(hop z).y = y-z.y-1 by simp [hop,h]; omega]
      exact up z _ (by simp [hop,h]) (by simp [hop,h]) (by simp [hop,h]) (by simp [hop,h]) _
    | rw [show y-(hop z).y = y-z.y+1 by simp [hop,h]; omega]
      exact down z _ (by simp [hop,h]) (by simp [hop,h]) (by simp [hop,h]) (by simp [hop,h]) _

theorem hop_ok (e : (hop z).ok = true) : z.ok = true := by
  cases h : z.h <;> simp [hop,h] at e <;> first | exact e | exact e.1

theorem hop_clock (z : Grid) : (hop z).clock = z.clock+1 := by cases h : z.h <;> simp [hop,h]

theorem hop_dist (m o : Nat) (z : Grid) (p : Cell) :
    dist m o (hop z) p = dist m o z p := by simp only [dist,hop_row]

theorem hop_state (m o : Nat) (e : (hop z).ok = true) :
    decode m o (hop z) = leave true (corner z o z.h) z.h (decode m o z).symbols := by
  have a : (decode m o (hop z)).symbols = (decode m o z).symbols := by
    funext p; exact congrArg (colour m) (hop_dist m o z p)
  have b : (hop z).h = Parity.turnRight z.h := by cases h : z.h <;> simp [hop,h,Parity.turnRight]
  have c : corner (hop z) o (hop z).h = neighbour (corner z o z.h) (Parity.turnRight z.h) := by
    cases h : z.h <;> simp [hop,h,corner,neighbour,Parity.turnRight,Nat.ble_eq] at e ⊢ <;> omega
  change State.mk _ _ (decode m o (hop z)).symbols = _
  rw [a,c,b]; rfl

/-- A physical state at a specified absolute clock, with a valid distance field. -/
structure Exact (m o : Nat) (z : Grid) : Prop where
  valid : Valid m o z
  orbit_eq : orbit (word m) z.clock = decode m o z

theorem Exact.swept (u : Exact m o z) (hm : m+1 < 4096) (go : Bool) :
    let w := paint m (reset m go) z
    Valid m o w ∧ orbit (word m) (w.clock + go.toNat) =
      leave go (corner w o w.h) w.h (decode m o w).symbols := by
  have bound := view_bound u.valid
  let r := sweep (reset m go) z.h (view m z)
  let w := place m z r
  have b : r.vals.bound m := sweep_bound bound go
  obtain ⟨g,loc,runEq⟩ := sweep_exact (beginAt m o z) bound go
  have eq : g = (decode m o w).symbols := loc.unique (placed_local z o hm b)
  refine ⟨place_valid u.valid hm b,?_⟩
  change orbit (word m) (z.clock + r.moves + go.toNat) = leave go (corner z o r.heading) r.heading (decode m o w).symbols
  rw [Nat.add_assoc,← eq]
  have e := congrFun (orbit_tail m z.clock) (r.moves+go.toNat)
  rw [u.orbit_eq] at e
  exact e.trans runEq

theorem Exact.advanced (u : Exact m o z) (hm : m+1 < 4096)
    (ok : (advance m z).ok = true) : Exact m o (advance m z) := by
  obtain ⟨v,h⟩ := u.swept hm true
  unfold advance at ok ⊢
  constructor
  · intro p
    rw [hop_dist]
    exact v p
  · rw [hop_clock,hop_state m o ok]
    exact h

theorem Exact.finished (u : Exact m o z) (hm : m+1 < 4096) :
    Exact m o (finish m z) := by
  obtain ⟨v,h⟩ := u.swept hm false
  exact ⟨v,h⟩

theorem ok_before {n : Nat} (ok : (iterate m n z).ok = true) : z.ok = true := by
  induction n generalizing z with
  | zero => exact ok
  | succ n ih =>
    have hk := ih (z := advance m z) ok
    exact hop_ok (z := paint m (Nat.succ m) z) hk

theorem Exact.many (u : Exact m o z) (hm : m+1 < 4096) (n : Nat)
    (ok : (iterate m n z).ok = true) : Exact m o (iterate m n z) := by
  induction n generalizing z with
  | zero => exact u
  | succ n ih =>
    rw [iterate] at ok ⊢
    exact ih (u.advanced hm (ok_before ok)) ok

/-- No reachability assumption. The first equation is a closed computation
for each chosen right count and the second checks the column guard. -/
theorem replay {n : Nat} (hm : m+1 < 4096) (cert : iterate m n (start o) = z)
    (ok : z.ok = true) :
    orbit (word m) (finish m z).clock = decode m o (finish m z) := by
  subst z
  have init : Exact m o (start o) := ⟨start_valid _ _,(initial _ _).symm⟩
  exact ((init.many hm n ok).finished hm).orbit_eq

end TurmiteLean.Highways.SingleRight.KernelMachine
