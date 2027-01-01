import Lower
namespace PairLaw

theorem join {s t u a b c h e q} (x : Run s t a b c) (y : Run t u h e q) :
    Run s u (a+h) (b+e) (c+q) := by
  induction x with
  | nil => simpa
  | step hi al _ ih =>
    simp only [Nat.add_assoc]
    exact Run.step hi al (ih y)

theorem repeatRun {s a b c} (x : Run s s a b c) (n : Nat) :
    Run s s (n*a) (n*b) (n*c) := by
  induction n with
  | zero => simpa using Run.nil s
  | succ n ih => simpa only [Nat.succ_mul] using join ih x

def valid (s t : State) (a b c : Nat) : List Nat → Bool
  | [] => s == t && a == 0 && b == 0 && c == 0
  | i :: w => decide (i < 4) && allow s i && decide (fifth s i ≤ a) &&
      decide (sixth s i ≤ b) && decide (skip s i ≤ c) &&
      valid (go s i) t (a-fifth s i) (b-sixth s i) (c-skip s i) w

theorem realize {s t a b c w} (ok : valid s t a b c w = true) : Run s t a b c := by
  induction w generalizing s a b c with
  | nil =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := ok
    exact Run.nil _
  | cons i w ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨hi,al⟩,f⟩,g⟩,l⟩,r⟩ := ok
    simpa only [Nat.add_sub_of_le f,Nat.add_sub_of_le g,Nat.add_sub_of_le l] using
      Run.step hi al (ih r)

theorem adjust {s t a b c h e q} (x : Run s t a b c)
    (ha : a = h) (hb : b = e) (hc : c = q) : Run s t h e q := by
  subst h e q
  exact x

-- Exterior entries 02
theorem emptyPair : Run start finish 0 0 0 :=
  realize (w := [0, 1, 2, 3]) (by decide +kernel)

-- Exterior entries 00013100
theorem outerOne : Run start finish 0 1 4 :=
  realize (w := [0, 1, 0, 0, 1, 3, 0, 1, 2, 1, 0, 1, 0, 1]) (by decide +kernel)

-- Exterior entries 1222222223322
theorem outerTwo : Run start finish 0 2 8 :=
  realize (w := [1, 2, 2, 2, 2, 2, 3, 2, 3, 0, 2, 2, 2, 3, 3, 2, 3, 2, 3]) (by decide +kernel)

-- Exterior entries 10112211
theorem innerOne : Run start finish 1 0 4 :=
  realize (w := [1, 2, 0, 1, 2, 3, 1, 1, 2, 2, 1, 2, 1, 2]) (by decide +kernel)

-- Exterior entries 0000320003333
theorem innerTwo : Run start finish 2 0 8 :=
  realize (w := [0, 1, 0, 0, 0, 3, 0, 2, 3, 0, 0, 0, 0, 3, 3, 3, 0, 3, 0]) (by decide +kernel)

-- Exterior entries 000132
theorem mixStart : Run start ⟨4,4,3,2,1⟩ 0 0 4 :=
  realize (w := [0, 1, 0, 0, 1, 3, 0, 1, 2, 2]) (by decide +kernel)

-- Exterior entries 013332
theorem mixLoop0 : Run ⟨4,4,3,2,1⟩ ⟨4,4,3,2,1⟩ 1 0 2 :=
  realize (w := [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 3, 3, 0, 1, 2, 3, 0, 1, 2, 2]) (by decide +kernel)

-- Exterior entries 022213
theorem mixLoop1 : Run ⟨4,4,3,2,1⟩ ⟨4,4,3,2,1⟩ 0 1 2 :=
  realize (w := [0, 1, 2, 3, 0, 2, 2, 3, 0, 1, 2, 3, 0, 1, 1, 3, 0, 1, 2, 3]) (by decide +kernel)

-- Exterior entries 22001
theorem mixEnd : Run ⟨4,4,3,2,1⟩ finish 1 1 2 :=
  realize (w := [2, 2, 0, 1, 2, 0, 1, 1, 2]) (by decide +kernel)

-- Exterior entries 1122200032
theorem innerStart : Run start ⟨4,4,4,2,1⟩ 1 0 7 :=
  realize (w := [1, 2, 1, 2, 2, 2, 0, 1, 2, 0, 0, 3, 0, 1, 2, 2]) (by decide +kernel)

-- Exterior entries 110123
theorem innerLoop0 : Run ⟨4,4,4,2,1⟩ ⟨4,4,4,2,1⟩ 1 0 2 :=
  realize (w := [1, 2, 3, 0, 1, 2, 3, 0, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]) (by decide +kernel)

-- Exterior entries 221133333
theorem innerEnd : Run ⟨4,4,4,2,1⟩ finish 2 0 5 :=
  realize (w := [2, 2, 1, 2, 1, 2, 3, 3, 3, 3, 0, 3, 0]) (by decide +kernel)

-- Exterior entries 000000000
theorem outerStart : Run start ⟨4,4,3,2,1⟩ 0 1 6 :=
  realize (w := [0, 1, 0, 0, 0, 0, 1, 2, 0, 1, 2, 3, 0, 0, 0]) (by decide +kernel)

-- Exterior entries 022213
theorem outerLoop0 : Run ⟨4,4,3,2,1⟩ ⟨4,4,3,2,1⟩ 0 1 2 :=
  realize (w := [0, 1, 2, 3, 0, 2, 2, 3, 0, 1, 2, 3, 0, 1, 1, 3, 0, 1, 2, 3]) (by decide +kernel)

-- Exterior entries 1002233322
theorem outerEnd : Run ⟨4,4,3,2,1⟩ finish 0 2 6 :=
  realize (w := [1, 0, 1, 0, 1, 2, 2, 3, 3, 3, 2, 3, 2, 3]) (by decide +kernel)

theorem attain (h e : Nat) : Run start finish h e (cost h e) := by
  match h,e with
  | 0,0 => exact emptyPair
  | 0,1 => exact outerOne
  | 0,2 => exact outerTwo
  | 1,0 => exact innerOne
  | 2,0 => exact innerTwo
  | 0,e+3 =>
    refine adjust (join (join outerStart (repeatRun outerLoop0 e)) outerEnd) ?_ ?_ ?_ <;>
      simp [cost,extra] <;> omega
  | h+3,0 =>
    refine adjust (join (join innerStart (repeatRun innerLoop0 h)) innerEnd) ?_ ?_ ?_ <;>
      simp [cost,extra] <;> omega
  | h+1,e+1 =>
    refine adjust (join (join mixStart (join (repeatRun mixLoop0 h) (repeatRun mixLoop1 e)))
      mixEnd) ?_ ?_ ?_ <;> simp [cost,extra] <;> omega

theorem sharp (h e : Nat) : Run start finish h e (cost h e) ∧
    ∀ q, Run start finish h e q → cost h e ≤ q := ⟨attain h e,fun _ => lower⟩

#print axioms sharp
end PairLaw
