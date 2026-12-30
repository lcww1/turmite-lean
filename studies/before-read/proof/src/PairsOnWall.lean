import Wall
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
namespace TurmiteLean.Highways.West.Repair
open Memory Short Finset

abbrev point (t : Nat) := pos LRRLL blank t
abbrev facing (t : Nat) := dir LRRLL blank t
abbrev steps (a n : Nat) (y : Int) := visitsFrom blank (-53,y) a n

def offset : Rotor → Int | .left => -1 | .right => 1
def vertical : Rotor → Side | .left => .south | .right => .north

def pending (t : Nat) (y : Int) (q : Rotor) :=
  point t = (-53,y+offset q) ∧ facing t = vertical q

def event (t : Nat) (y : Int) (q : Rotor) :=
  point t = (-53,y) ∧ turnAt blank t = q

theorem next_move (t : Nat) :
    point (t+1) = neighbour (point t) (Parity.turn (turnAt blank t) (facing t)) ∧
    facing (t+1) = Parity.turn (turnAt blank t) (facing t) := ⟨rfl,rfl⟩

theorem no_east {t : Nat} (a : -53 ≤ (point t).1) :
    (point (t+1)).1 = -53 → facing (t+1) ≠ .east := by
  rw [(next_move t).1,(next_move t).2]
  intro k e
  rw [e] at k
  simp only [neighbour] at k
  omega

theorem conserving (t : Nat) (y : Int) (q : Rotor) (e : y%2=0)
    (a : (point t).1 = -53 → facing t ≠ .east)
    (b : -53 ≤ (point (t+1)).1) :
    (event t y q ↔ pending (t+1) y q) ∧
    (event t (y+offset q) q ↔ pending t y q) := by
  have p := aligned_from_blank LRRLL t
  unfold alignedHead at p
  change ((point t).1+(point t).2)%2 =
    (match facing t with | .west | .east => 1 | .north | .south => 0) at p
  unfold event pending
  rw [(next_move t).1,(next_move t).2]
  rw [(next_move t).1] at b
  generalize point t = z at *
  generalize facing t = d at *
  generalize turnAt blank t = r at *
  rcases z with ⟨x,h⟩
  cases d <;> cases r <;> cases q <;>
    simp [offset,vertical,Parity.turn,Parity.turnLeft,Parity.turnRight,neighbour] at * <;> omega

theorem shade {a : Nat} (s : Column blank a) (y : Int) (n : Nat) :
    ink LRRLL blank (a+n) (-53,y) = (profile y + steps a n y)%5 := by
  induction n with
  | zero =>
    rw [Nat.add_zero,s]
    change _ = (profile y + 0)%5
    unfold profile;split_ifs <;> decide +kernel
  | succ n ih =>
    change (if (-53,y) = point (a+n) then (old LRRLL blank (a+n)+1)%5
      else ink LRRLL blank (a+n) (-53,y)) = _
    unfold steps at *
    rw [visitsFrom]
    by_cases z : point (a+n) = (-53,y)
    · have h : old LRRLL blank (a+n) = ink LRRLL blank (a+n) (-53,y) := by rw [← z];rfl
      rw [ite_eq_left z.symm,ite_eq_left z,h,ih];omega
    rw [ite_eq_right (Ne.symm z),ite_eq_right z,ih,Nat.add_zero]

open scoped Classical in
theorem more {a : Nat} (s : Column blank a) (y : Int) (q : Rotor) (n : Nat) :
    hits (profile y) q (steps a (n+1) y) =
    hits (profile y) q (steps a n y) + if event (a+n) y q then 1 else 0 := by
  unfold steps event
  rw [visitsFrom]
  by_cases z : point (a+n) = (-53,y)
  · have h : old LRRLL blank (a+n) = ink LRRLL blank (a+n) (-53,y) := by rw [← z];rfl
    rw [ite_eq_left z,hits,turnAt,h,shade s]
    simp only [z,true_and,steps]
  rw [ite_eq_right z,Nat.add_zero,ite_eq_right (fun h => z h.1),Nat.add_zero]

open scoped Classical in
theorem physical {a n : Nat} (s : Column blank a)
    (start : -53 < (point a).1)
    (safe : ∀ i ≤ n, -53 ≤ (point (a+i)).1)
    (stop : facing (a+n) = .west) : balanced (steps a n) := by
  have aux (y : Int) (e : y%2 = 0) (q : Rotor) (i : Nat) (l : i ≤ n) :
      hits (profile y) q (steps a i y) =
      hits (profile (y+offset q)) q (steps a i (y+offset q)) +
        if pending (a+i) y q then 1 else 0 := by
    induction i with
    | zero =>
      have p : ¬ pending a y q := by
        intro v
        rw [v.1] at start
        exact (lt_irrefl _ start)
      simp [steps,visitsFrom,hits,p]
    | succ i ih =>
      have no : (point (a+i)).1 = -53 → facing (a+i) ≠ .east := by
        cases i with
        | zero => simp only [Nat.add_zero];intro k;omega
        | succ i => exact no_east (safe i (by omega))
      obtain ⟨u,v⟩ := conserving (a+i) y q e no (safe (i+1) l)
      rw [more s,more s,ih (by omega),if_congr u rfl rfl,if_congr v rfl rfl, Nat.add_assoc a i 1]
  have fin (y : Int) (e : y%2=0) (q : Rotor) :
      hits (profile y) q (steps a n y) =
        hits (profile (y+offset q)) q (steps a n (y+offset q)) := by
    have h := aux y e q n le_rfl
    have p : ¬ pending (a+n) y q := by
      unfold pending
      cases q <;> simp [stop,vertical]
    rwa [ite_eq_right p,Nat.add_zero] at h
  intro y e
  exact ⟨fin y e .left,fin y e .right⟩
#print axioms physical
end TurmiteLean.Highways.West.Repair
