import PlaneForever

/- A conditional exclusion. All times here are relative to a Good window.
   One coordinate is enough, even if its putative translation were zero. -/
namespace Sweeper

theorem clock_triples (j n : Nat) :
    tsum 2 n (3*j) = j*(2926 + 72*n + 108*j) := by
  induction j generalizing n with
  | zero => simp [tsum]
  | succ j ih =>
    rw [Nat.mul_succ]
    change (12*(2+2*n) + 898) + ((12*(2+2*(n+1)) + 934) +
      ((12*(2+2*(n+1+1)) + 1058) + tsum 2 (n+1+1+1) (3*j))) = _
    rw [ih]
    grind

theorem stride (X : Nat → Int) (A P : Nat) (u : Int)
    (ht : ∀ t, A ≤ t → X (t+P) = X t + u) (t : Nat) (h : A ≤ t) (j : Nat) :
    X (t+P*j) = X t + j*u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ht _ (by omega), ih, Int.natCast_succ, Int.add_mul]
    omega

def start2 (p : Int → Int → Nat) (ox oy : Int) : PSt := ⟨p,ox,oy+20,3⟩

theorem sample_x (p : Int → Int → Nat) (ox oy : Int)
    (g : Good ox oy (initQ 2 107).g p) (j : Nat) :
    (runP (j*(10630+108*j)) (start2 p ox oy)).x = ox-9*(j:Int) := by
  have a := (forever (3*j) 2 107 ox oy p (by decide) g).1
  rw [clock_triples, show (2+3*j)%3 = 2 by omega] at a
  rw [show (initQ 2 107).x = 0 from rfl, Int.add_zero] at a
  change (runP (j*(10630+108*j)) (start2 p ox oy)).x =
    ox - 3 * ((↑(3*j : Nat)) : Int) + 0 at a
  omega

theorem noXTranslation (p : Int → Int → Nat) (ox oy : Int)
    (g : Good ox oy (initQ 2 107).g p) (A P : Nat) (hP : P > 0) (u : Int) :
    ¬ ∀ t, A ≤ t → (runP (t+P) (start2 p ox oy)).x =
        (runP t (start2 p ox oy)).x + u := by
  intro ht
  let X := fun t => (runP t (start2 p ox oy)).x
  have pat (j : Nat) (hj : A ≤ j) :
      ox-9*(P:Int)*j = X (P*A) + (((j:Int)*(10630+108*P*j)-A)*u) := by
    have hp : A ≤ P*A := Nat.le_mul_of_pos_left A hP
    let m := j*(10630+108*P*j)
    have hm : A ≤ m := Nat.le_trans hj (Nat.le_mul_of_pos_right j (by omega))
    have b := stride X A P u ht (P*A) hp (m-A)
    rw [← Nat.mul_add, Nat.add_sub_of_le hm] at b
    have c : P*m = P*j*(10630+108*(P*j)) := by unfold m; grind
    rw [c, Int.natCast_sub hm] at b
    have a : X (P*j*(10630+108*(P*j))) = ox-9*(↑(P*j : Nat) : Int) :=
      sample_x p ox oy g (P*j)
    rw [a] at b
    unfold m at b
    simp only [Int.natCast_mul, Int.natCast_add] at b
    grind
  have a := pat A (by omega)
  have b := pat (A+1) (by omega)
  have c := pat (A+2) (by omega)
  simp only [Int.natCast_add, Int.natCast_one] at b c
  have e : 216*(P:Int)*u = 0 := by grind
  have hu : u = 0 := (Int.mul_eq_zero.mp e).resolve_left (by omega)
  rw [hu, Int.mul_zero] at a b
  grind
end Sweeper

#print axioms Sweeper.noXTranslation

namespace Sweeper

/- LRLRRR in east/north coordinates, with the same direction numbers N,E,S,W.
   The other model's positive y points south. Mirroring across the north axis
   therefore negates both stored coordinates and exchanges east and west. -/
def lrStep (s : PSt) : PSt :=
  let c := s.p s.x s.y
  let h := (s.h + (if c=0 ∨ c=2 then 3 else 1)) % 4
  ⟨fun a b => if a=s.x ∧ b=s.y then (c+1)%6 else s.p a b,
   s.x + dx h, s.y - dy h, h⟩

def mirror (s : PSt) : PSt :=
  ⟨fun a b => s.p (-a) (-b), -s.x, -s.y, (4-s.h)%4⟩

theorem mirrored_step (s : PSt) (h : s.h < 4) : mirror (lrStep s) = stepP (mirror s) := by
  obtain ⟨p,x,y,d⟩ := s
  change d < 4 at h
  have hh (a b : Int) : (-a=x ∧ -b=y) ↔ (a= -x ∧ b= -y) := by omega
  have hd : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  rcases hd with rfl|rfl|rfl|rfl <;> by_cases hc : p x y=0 ∨ p x y=2 <;>
    simp [lrStep, stepP, mirror, turn, hc, hh, dx, dy] <;> omega

def runLR : Nat → PSt → PSt
  | 0,s => s
  | k+1,s => runLR k (lrStep s)

theorem mirrored_run (n : Nat) (s : PSt) (h : s.h < 4) :
    mirror (runLR n s) = runP n (mirror s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [runLR, ih _ (Nat.mod_lt _ (by decide : 0<4)), mirrored_step s h, runP]

def blankLR : PSt := ⟨fun _ _ => 0,0,0,0⟩

/-- This is the finite hypothesis to check by external replay. -/
def entrance (s : PSt) : Prop :=
  s.x=1870 ∧ s.y=1057 ∧ s.h=1 ∧ Good (-1870) (-1077) (initQ 2 107).g (mirror s).p

theorem blank_if_entry (t0 : Nat) (he : entrance (runLR t0 blankLR))
    (A P : Nat) (hP : P > 0) (u : Int) :
    ¬ ∀ t, A ≤ t → (runLR (t+P) blankLR).x = (runLR t blankLR).x + u := by
  intro tail
  let s := runLR t0 blankLR
  have hx : s.x = 1870 := he.1
  have hy : s.y = 1057 := he.2.1
  have hh : s.h = 1 := he.2.2.1
  have same : mirror s = start2 (mirror s).p (-1870) (-1077) := by
    simp [mirror, start2, hx, hy, hh]
  have lift (t : Nat) :
      (runP t (start2 (mirror s).p (-1870) (-1077))).x = -(runLR (t0+t) blankLR).x := by
    rw [← same, ← mirrored_run t s (by omega)]
    have add (a b : Nat) (z : PSt) : runLR (a+b) z = runLR b (runLR a z) := by
      induction a generalizing z with
      | zero => simp [runLR]
      | succ a ih =>
        rw [Nat.succ_add, runLR, ih, runLR]
    rw [add t0 t]
    rfl
  apply noXTranslation (mirror s).p (-1870) (-1077) he.2.2.2 A P hP (-u)
  intro t ht
  rw [lift, lift, ← Nat.add_assoc, tail (t0+t) (by omega)]
  omega
end Sweeper

#print axioms Sweeper.blank_if_entry
