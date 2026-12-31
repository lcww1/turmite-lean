import Redraw.Sync
import EvenDilation.EvenRuns

/-!
Identify the class partition with the two cyclic prefix parities, for
any starting phase in the aligned presentation. A global complement of
either parity is irrelevant. Also give an explicit dilation coupling.
-/
namespace TurmiteLean.Redraw
open TurmiteLean.Highways TurmiteLean.EvenDilation

def bit (r : Rotor) (a : Option Rotor) : Nat :=
  if a = some r then 1 else 0

/-- Parity of the number of turns r in the first i letters, read from
offset a in the literal doubled word. -/
def flag (v : Word) (a : Nat) (r : Rotor) : Nat → Nat
  | 0 => 0
  | i+1 => (flag v a r i +
      if letter (dilate v 2 (by decide)) ((a+i) % size v) = r then 1 else 0) % 2

theorem bit_step (v : Word) (r : Rotor) (i : Nat) (h : i < size v) :
    bit r (tag v ((i+1) % size v)) =
      (bit r (tag v i) + if letter v (i/2) = r then 1 else 0) % 2 := by
  unfold size at *
  have q : (i+1) % (2*v.turns.length) % 2 = (i+1)%2 :=
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)
  by_cases hi : i%2 = 0
  · have lt : i+1 < 2*v.turns.length := by omega
    rw [Nat.mod_eq_of_lt lt]
    simp only [tag,hi,ite_true,ite_eq_right (by omega : (i+1)%2 ≠ 0),
      show (i+1)/2 = i/2 by omega,bit]
    by_cases b : letter v (i/2) = r <;> simp [b]
  · have z : (i+1) % (2*v.turns.length) % 2 = 0 := by omega
    by_cases b : letter v (i/2) = r <;> simp [tag,bit,hi,z,b]

theorem prefix_bit (v : Word) (a : Nat) (r : Rotor) (i : Nat) :
    flag v a r i =
    (bit r (tag v (a % size v)) + bit r (tag v ((a+i) % size v))) % 2 := by
  induction i with
  | zero => simp only [flag,Nat.add_zero]; omega
  | succ i ih =>
    rw [flag,ih,letter_dilate,Nat.mod_add_mod]
    have b := bit_step v r ((a+i) % size v) (Nat.mod_lt _ (size_pos v))
    rw [Nat.mod_add_mod, Nat.add_assoc] at b
    rw [b]
    omega

/-- Equality of both source flags is exactly equality of the three tags. -/
theorem flag_partition (v : Word) (a i j : Nat) :
    (∀ r, flag v a r i = flag v a r j) ↔
    tag v ((a+i) % size v) = tag v ((a+j) % size v) := by
  simp only [prefix_bit]
  generalize tag v (a % size v) = o
  generalize tag v ((a+i) % size v) = p
  generalize tag v ((a+j) % size v) = q
  constructor
  · intro h
    have l := h .left
    have r := h .right
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some y => cases y <;> simp [bit] at l r <;> omega
    | some x =>
      cases q with
      | none => cases x <;> simp [bit] at l r <;> omega
      | some y => cases x <;> cases y <;> first | rfl | (simp [bit] at l r; omega)
  · rintro rfl _
    rfl

/-- A legal free slot. A locked site can use its current representative. -/
def slot (v : Word) (i : Fin v.turns.length) : Draw v where
  pick a := if a%2 = 0 then 2*i.val else a
  valid a h := by
    split
    · unfold size; omega
    · exact h
  keep a _ := by
    by_cases h : a%2 = 0 <;> simp [tag,h]

theorem slot_match {v w : Word} {i : Fin v.turns.length} {j : Fin w.turns.length}
    (eq : letter v i.val = letter w j.val) : Matched (slot v i) (slot w j) := by
  intro a b _ _ ha hb
  simpa [slot,ha,hb] using eq

theorem dilation_word (v : Word) (k : Nat) (hk : 0 < k) :
    dilate (dilate v k hk) 2 (by decide) = dilate (dilate v 2 (by decide)) k hk := by
  rw [dilate_dilate,dilate_dilate]
  simp [Nat.mul_comm]

def parent (v : Word) (k : Nat) (hk : 0 < k) (j : Fin (dilate v k hk).turns.length) :
    Fin v.turns.length :=
  ⟨j.val/k, by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    exact Nat.lt_of_lt_of_eq j.isLt ((length_dilate v k hk).trans (Nat.mul_comm _ _))⟩

/-- Ordered free-class draws in a dilation: the longer slot divided by k
is the original slot. The two poses agree at the SAME physical time. -/
theorem dilation_poses (v : Word) (k : Nat) (hk : 0 < k)
    (slots : Nat → Fin (dilate v k hk).turns.length) (n : Nat) :
    (walk (fun j => slot v (parent v k hk (slots j))) 0 n).1.pos =
    (walk (fun j => slot (dilate v k hk) (slots j)) 0 n).1.pos := by
  apply (pose_and_classes (size_pos v) (size_pos (dilate v k hk)) (by rfl)
    (D := fun j => slot v (parent v k hk (slots j)))
    (E := fun j => slot (dilate v k hk) (slots j)) ?_ n).1
  intro j
  apply slot_match
  rw [letter_dilate]
  rfl

end TurmiteLean.Redraw
