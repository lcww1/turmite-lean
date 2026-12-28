import Analysis

/- A first arrival in a fresh half-plane. The coordinate pointing outward
is called east in the local frame, so its perpendicular left is north. -/
namespace TurmiteLean.Highways.Islands
open Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def view (h : Side) (u z : Cell) : Cell :=
  let x := z.1-u.1
  let y := z.2-u.2
  match h with
  | .east => (x,y)
  | .north => (y,-x)
  | .west => (-x,-y)
  | .south => (-y,x)

def face (h d : Side) : Side :=
  match h with
  | .east => d
  | .north => Parity.turnRight d
  | .west => d.opposite
  | .south => Parity.turnLeft d

def level (h : Side) (z : Cell) : Int := (view h (0,0) z).1

theorem first_coord (h u z) : (view h u z).1 = level h z - level h u := by
  cases h <;> simp [level,view] <;> omega

theorem view_inj (h u a b) : view h u a = view h u b ↔ a=b := by
  cases h <;> simp [view,Prod.ext_iff] <;> omega

theorem turn_face (h r d) : face h (Parity.turn r d) = Parity.turn r (face h d) := by
  cases h <;> cases r <;> cases d <;> rfl

theorem view_move (h u z d) : view h u (neighbour z d) = neighbour (view h u z) (face h d) := by
  cases h <;> cases d <;>
    simp [view,neighbour,face,Parity.turnLeft,Parity.turnRight,Side.opposite,Prod.ext_iff] <;> omega

/-- Only the untouched half-plane is modelled. Elsewhere both turns are allowed,
including inconsistent choices. A successful check therefore covers every past. -/
def safe : Nat → Cell → Side → (Cell → Nat) → Bool
  | 0,_,_,_ => true
  | n+1,z,d,f =>
    if z.1 ≥ 2 then false
    else if z.1 + (n:Int) < 2 then true
    else if z.1 < 0 then
      safe n (neighbour z (Parity.turnLeft d)) (Parity.turnLeft d) f &&
      safe n (neighbour z (Parity.turnRight d)) (Parity.turnRight d) f
    else
      let e := Parity.turn (letter rule (f z)) d
      safe n (neighbour z e) e (fun p => if p=z then (f z+1)%16 else f p)

theorem check24 : safe 24 (0,0) .east (fun _ => 0) = true := by
  set_option maxHeartbeats 18000000 in decide +kernel

variable {s : State}
theorem step_bound (h : Side) (t : Nat) :
    level h (pos rule s (t+1)) ≤ level h (pos rule s t)+1 := by
  rw [next_pos]
  cases h <;> cases dir rule s (t+1) <;> simp [neighbour,level,view] <;> omega

theorem many_bound (h : Side) (t k : Nat) :
    level h (pos rule s (t+k)) ≤ level h (pos rule s t)+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := step_bound (s:=s) h (t+k)
    rw [← Nat.add_assoc]
    omega

theorem safe_sound {h : Side} {u : Cell} {n t : Nat} {f : Cell → Nat}
    (matchInk : ∀ c, 0 ≤ (view h u c).1 → ink rule s t c = f (view h u c))
    (check : safe n (view h u (pos rule s t)) (face h (dir rule s t)) f = true)
    (k : Nat) (hk : k<n) : level h (pos rule s (t+k)) < level h u + 2 := by
  induction n generalizing t k f with
  | zero => omega
  | succ n ih =>
    simp only [safe] at check
    split at check
    · contradiction
    rename_i lt
    rw [first_coord] at lt
    cases k with
    | zero => rw [Nat.add_zero]; omega
    | succ k =>
      split at check
      · rename_i fast
        rw [first_coord] at fast
        have := many_bound (s:=s) h t (k+1)
        omega
      rw [show t+(k+1)=t+1+k by omega]
      split at check
      · rename_i behind
        refine ih (t:=t+1) (f:=f) ?_ ?_ k (by omega)
        · intro c hc
          have ne : c ≠ pos rule s t := by rintro rfl; omega
          rw [next_ink,ite_eq_right ne,matchInk c hc]
        · rw [next_pos,next_dir,view_move,turn_face]
          have pair := Bool.and_eq_true_iff.mp check
          cases letter rule (old rule s t)
          · exact pair.1
          · exact pair.2
      · rename_i front
        have read : old rule s t = f (view h u (pos rule s t)) :=
          matchInk (pos rule s t) (by omega)
        refine ih (t:=t+1) (f:=fun p => if p=view h u (pos rule s t)
          then (f (view h u (pos rule s t))+1)%16 else f p) ?_ ?_ k (by omega)
        · intro c hc
          rw [next_ink,read,matchInk c hc]
          simp only [view_inj]
          rfl
        · rw [next_pos,next_dir,view_move,turn_face,read]
          exact check

theorem two_layers {t : Nat} {h : Side}
    (enter : dir rule s t = h)
    (clear : ∀ z, level h (pos rule s t) ≤ level h z → ink rule s t z = 0)
    (k : Nat) (hk : k<24) :
    level h (pos rule s (t+k)) < level h (pos rule s t)+2 := by
  apply safe_sound (f:=fun _ => 0) _ _ k hk
  · intro z hz
    rw [first_coord] at hz
    exact clear z (by omega)
  · have origin (u) : view h u u = (0,0) := by cases h <;> simp [view]
    have axis : face h h = .east := by cases h <;> rfl
    rw [origin,enter,axis]
    exact check24

theorem first_heading (h : Side) (z : Cell) (d : Side)
    (gt : level h z < level h (neighbour z d)) : d = h := by
  cases h <;> cases d <;> first | rfl | (simp [level,view,neighbour] at gt <;> omega)

/-- The growth bound holds from any previously painted region with a known
outer boundary, without assumptions about the motion inside that region. -/
theorem growth (h : Side) (B : Int) (inside : level h s.cell ≤ B)
    (blankBeyond : ∀ z, B < level h z → s.symbols z = 0) (t : Nat) :
    12 * (level h (pos rule s t) - B) ≤ (t:Int)+23 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    let H := level h (pos rule s t)
    change 12 * (H - B) ≤ _
    by_cases small : H ≤ B+2
    · by_cases ht : t=0
      · subst t
        change 12 * (level h s.cell - B) ≤ _
        omega
      omega
    obtain ⟨a,ha,early⟩ := exists_least_nat (fun i => H-2 ≤ level h (pos rule s i))
        (show ∃ i, H-2 ≤ level h (pos rule s i) from ⟨t,by unfold H;omega⟩)
    cases a with
    | zero =>
      change H-2 ≤ level h s.cell at ha
      omega
    | succ a =>
      have prev := early a (by omega)
      have bump := step_bound (s:=s) h a
      have exactLevel : level h (pos rule s (a+1)) = H-2 := by omega
      have past : a+1 < t := by
        have lo : a+1 ≤ t := Nat.le_of_not_lt (fun hl => early t hl (by unfold H;omega))
        unfold H at exactLevel
        exact Nat.lt_of_le_of_ne lo (fun e => by rw [e] at exactLevel; omega)
      have entry : dir rule s (a+1) = h := by
        apply first_heading h (pos rule s a)
        rw [← next_pos]
        omega
      have clear : ∀ z, level h (pos rule s (a+1)) ≤ level h z → ink rule s (a+1) z=0 := by
        intro z hz
        rw [untouched (Nat.zero_le (a+1)) (fun j _ hj eq => early j hj (by rw [eq];omega))]
        exact blankBeyond z (by omega)
      have gap : 24 ≤ t-(a+1) := by
        apply Nat.le_of_not_lt
        intro short
        have u := two_layers entry clear _ short
        rw [Nat.add_sub_of_le (by omega : a+1≤t)] at u
        unfold H at exactLevel
        omega
      have h0 := ih (a+1) past
      omega

theorem add_level (h : Side) (z v : Cell) : level h (shift v z) = level h z + level h v := by
  cases h <;> simp [level,view,shift] <;> omega

theorem projected_speed {a p : Nat} {v : Cell} (tr : Translates rule blank a p v)
    (h : Side) : 12 * level h v ≤ (p:Int) := by
  apply Int.le_of_not_gt
  intro bad
  have climb (n : Nat) : (n:Int) + 12 * level h (pos rule blank a) ≤
      12 * level h (pos rule blank (a+n*p)) - (n*p : Nat) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,tr _ (by omega),add_level]
      omega
  let n := ((a:Int)+24-12*level h (pos rule blank a)).toNat
  have b := growth (s:=blank) h 0 (by cases h <;> decide) (fun _ _ => rfl) (a+n*p)
  have e := climb n
  have : (a:Int)+24-12*level h (pos rule blank a) ≤ (n:Int) := by unfold n;omega
  omega

theorem speed {a p : Nat} {v : Cell} (tr : Translates rule blank a p v) :
    12 * max v.1.natAbs v.2.natAbs ≤ p := by
  have e := projected_speed tr .east
  have w := projected_speed tr .west
  have n := projected_speed tr .north
  have s := projected_speed tr .south
  simp only [level,view] at e w n s
  omega

end TurmiteLean.Highways.Islands

