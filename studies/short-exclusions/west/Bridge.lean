import Verified
namespace TurmiteLean.Highways.GrowingStrips.West
open SweepTape

private theorem absent (xs : List Nat) (i : Int) (h : i<0 ∨ i≥xs.length) :
    lookup xs i=0 := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons] at h
    rw [lookup,ite_eq_right (by omega)]
    exact ih _ (by omega)

def cols := (shape.atN 0).cols
private theorem bound (k : Int) : lookup cols k<4096^22 := by
  have len : cols.length=93 := by decide +kernel
  by_cases h : k<0 ∨ k≥cols.length
  · rw [absent cols _ h]; decide
  have small : ∀ i : Fin 93, lookup cols (↑i.val)<4096^22 := by decide +kernel
  have b := small ⟨k.toNat,by omega⟩
  simpa [show (k.toNat:Int)=k by omega] using b

private theorem upper_zero (k : Int) (j : Nat) (h : 22≤j) : countAt (lookup cols k) j=0 := by
  have e (a n : Nat) : countAt a n=(a/4096^n)%4096 := by
    induction n generalizing a with
    | zero => simp [countAt]
    | succ n ih => rw [countAt, ih,Nat.div_div_eq_div_mul,Nat.pow_succ']
  have le := Nat.pow_le_pow_right (by decide : 0<4096) h
  rw [e,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (bound k) le)]

def agreesAt (a : Nat) (i j : Nat) : Bool :=
  decide (label a ((21-j)*320+i)=countAt (lookup cols (↑i-204)) j%8)
def planeCheck (a : Nat) := (List.range 320).all fun i =>
  (List.range 22).all fun j => agreesAt a i j

theorem toEntry {a : Nat} (reach : Moves 6572617 ⟨57740,0,0⟩ ⟨4450,3,a⟩)
    (test : planeCheck a=true) : Entrance := by
  have run := fromBlank reach
  unfold Entrance atTime
  rw [run]
  refine ⟨?_,?_,?_⟩
  · change (viewed .west (unpack ⟨4450,3,0⟩)).cell = _
    decide +kernel
  · rfl
  intro y j
  change paint a (-(159+↑j),y)=countAt (lookup cols (y-64)) j%8
  by_cases h : inside (-(159+↑j),y)
  · have bounds := h
    simp only [inside] at bounds
    rw [paint,ite_eq_left h]
    simp only [planeCheck,List.all_eq_true,List.mem_range,agreesAt,decide_eq_true_eq] at test
    have z := test (y+140).toNat (by omega) j (by omega)
    rw [show (↑(y+140).toNat:Int)-204=y-64 by omega] at z
    rw [show slot (-(159+↑j),y)=(21-j)*320+(y+140).toNat by unfold slot; dsimp; omega]
    exact z
  · rw [paint,ite_eq_right h]
    by_cases big : 22≤j
    · rw [upper_zero _ j big]
    have len : cols.length=93 := by decide +kernel
    simp only [inside] at h
    rw [absent cols _ (by omega)]
    have trivial_zero (m : Nat) : countAt 0 m=0 := by
      induction m with
      | zero => rfl
      | succ j ih => exact ih
    rw [trivial_zero]
end TurmiteLean.Highways.GrowingStrips.West
