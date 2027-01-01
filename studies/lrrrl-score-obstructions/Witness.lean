import Words
namespace Five
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def valid (f : Face) (s : Nat) : List Nat → Bool
  | [] => s == f.finalKey
  | i :: is => decide (i < 4) && go s i != 0 && valid f (go s i) is

def replay (s : Nat) : List Nat → List Event
  | [] => []
  | i :: is => event s i :: replay (go s i) is

theorem sound {f s w} (ok : valid f s w = true) : History f s (replay s w) := by
  induction w generalizing s with
  | nil =>
    simp [valid] at ok
    subst s
    exact .done
  | cons i is ih =>
    simp [valid] at ok
    exact .step ok.1.1 ok.1.2 (ih ok.2)

theorem attaina : ∃ h, History fa fa.root h ∧ score fa h = 100 :=
  ⟨replay fa.root worda, sound (by decide +kernel), by decide +kernel⟩
#print axioms attaina

theorem attainb : ∃ h, History fb fb.root h ∧ score fb h = 1901 :=
  ⟨replay fb.root wordb, sound (by decide +kernel), by decide +kernel⟩
#print axioms attainb

theorem attainc : ∃ h, History fc fc.root h ∧ score fc h = 1073 :=
  ⟨replay fc.root wordc, sound (by decide +kernel), by decide +kernel⟩
#print axioms attainc

theorem attaind : ∃ h, History fd fd.root h ∧ score fd h = 928 :=
  ⟨replay fd.root wordd, sound (by decide +kernel), by decide +kernel⟩
#print axioms attaind

theorem attaine : ∃ h, History fe fe.root h ∧ score fe h = 1152 :=
  ⟨replay fe.root worde, sound (by decide +kernel), by decide +kernel⟩
#print axioms attaine
end Five
