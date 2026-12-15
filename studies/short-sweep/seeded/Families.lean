import DCounters
/-!
# Two complete progressions of least positional periods

The first two terms of each progression are complete finite certificates.
Thereafter a pair of block constructions supplies the even and odd terms.
All fields are finite and palette-valued. A claimed shorter translation
may begin after an arbitrary transient and need not respect headings.
-/
namespace Diagonal

def word7 (i : Nat) : Bool := [false,false,true,false,true,true,false][i%7]'(by simp;omega)
def word8 (i : Nat) : Bool := [false,false,true,false,true,true,false,false][i%8]'(by simp;omega)
def word9 (i : Nat) : Bool := [false,false,true,false,true,true,false,false,false][i%9]'(by simp;omega)

theorem fits7 : Extends word7 := by
  intro i hi
  have h : ∀ j : Fin 9, word7 j.val = opening j.val := by decide +kernel
  exact h ⟨i,hi⟩

theorem fits8 : Extends word8 := by
  intro i hi
  have h : ∀ j : Fin 9, word8 j.val = opening j.val := by decide +kernel
  exact h ⟨i,hi⟩

theorem fits9 : Extends word9 := by
  intro i hi
  have h : ∀ j : Fin 9, word9 j.val = opening j.val := by decide +kernel
  exact h ⟨i,hi⟩

theorem progressions {m : Nat} {f : Policy} (hm : 0<m) (ext : Extends f)
    (periodic : ∀ i, f i = f (i%m)) (n : Nat) :
    Realises f m (168+64*n) ∧ Realises f m (216+64*n) := by
  match n with
  | 0 =>
    have a := finite168.realises hm ext periodic
    have b := finite216.realises hm ext periodic
    rw [value168] at a
    rw [value216] at b
    exact ⟨a,b⟩
  | 1 =>
    have a := finite232.realises hm ext periodic
    have b := finite280.realises hm ext periodic
    rw [value232] at a
    rw [value280] at b
    exact ⟨a,b⟩
  | j+2 =>
    rcases Nat.mod_two_eq_zero_or_one j with he | ho
    · have a := pump296.family hm ext periodic (j/2)
      have b := pump344.family hm ext periodic (j/2)
      rw [base296,gain296] at a
      rw [base344,gain344] at b
      rw [show 168+64*(j+2) = 296+128*(j/2) by omega,
          show 216+64*(j+2) = 344+128*(j/2) by omega]
      exact ⟨a,b⟩
    · have a := pump360.family hm ext periodic (j/2)
      have b := pump408.family hm ext periodic (j/2)
      rw [base360,gain360] at a
      rw [base408,gain408] at b
      rw [show 168+64*(j+2) = 360+128*(j/2) by omega,
          show 216+64*(j+2) = 408+128*(j/2) by omega]
      exact ⟨a,b⟩

theorem seven_letter (n : Nat) :
    Realises word7 7 (168+64*n) ∧ Realises word7 7 (216+64*n) :=
  progressions (by decide) fits7 (by intro i; simp [word7]) n

theorem eight_letter (n : Nat) :
    Realises word8 8 (168+64*n) ∧ Realises word8 8 (216+64*n) :=
  progressions (by decide) fits8 (by intro i; simp [word8]) n

theorem nine_letter (n : Nat) :
    Realises word9 9 (168+64*n) ∧ Realises word9 9 (216+64*n) :=
  progressions (by decide) fits9 (by intro i; simp [word9]) n

end Diagonal
#print axioms Diagonal.progressions
#print axioms Diagonal.seven_letter
#print axioms Diagonal.eight_letter
#print axioms Diagonal.nine_letter
