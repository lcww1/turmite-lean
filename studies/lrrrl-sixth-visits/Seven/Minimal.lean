import Seven
import Examples
namespace Seven
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def play (f : Face) (s : Nat) : List Nat → Option (List Event)
  | [] => if s = f.finalKey then some [] else none
  | i::is => if i < 4 ∧ go s i ≠ 0 then
      (play f (go s i) is).map (fun h => event s i :: h) else none

theorem sound {f s w h} (ok : play f s w = some h) : History f s h := by
  induction w generalizing s h with
  | nil =>
    simp only [play] at ok
    split at ok
    · simp only [Option.some.injEq] at ok
      subst s h
      exact .done
    · contradiction
  | cons i t ih =>
    simp only [play] at ok
    split at ok
    · rename_i r
      cases e : play f (go s i) t with
      | none => simp [e] at ok
      | some u =>
        simp only [e,Option.map_some,Option.some.injEq] at ok
        subst h
        exact .step r.1 r.2 (ih e)
    · contradiction

-- Each position counts the two arrivals at the specified shared visit.
def demands (b c d : List Event) : List Nat :=
  ([1,2,3,4,5,10].map fun n => hit (trace 2 b) n + hit (trace 0 c) n) ++
  ([5,10].map fun n => hit (trace 1 c) n + hit (trace 3 d) n) ++
  ([5,10].map fun n => hit (trace 3 c) n + hit (trace 1 d) n)

def exactDrop (b c d : List Event) (i : Nat) : Bool :=
  (List.range 10).all fun j => ((demands b c d).getD j 0 == 1) == (j != i)

def checkDrop (i : Nat) :=
  match play fb B (wordB.getD i []), play fc C (wordC.getD i []), play fd D (wordD.getD i []) with
  | some b, some c, some d => exactDrop b c d i
  | _,_,_ => false

theorem certificates : (List.range 10).all checkDrop = true := by decide +kernel

theorem minimal (i : Nat) (hi : i < 10) :
    ∃ b c d, History fb B b ∧ History fc C c ∧ History fd D d ∧
      ∀ j, j < 10 → ((demands b c d).getD j 0 = 1 ↔ j ≠ i) := by
  have ok := List.all_eq_true.mp certificates i (List.mem_range.mpr hi)
  unfold checkDrop at ok
  split at ok
  · rename_i b c d eb ec ed
    refine ⟨b,c,d,sound eb,sound ec,sound ed,?_⟩
    intro j hj
    have p := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
    have r := beq_iff_eq.mp p
    rw [← beq_iff_eq, r]
    simp
  · contradiction

#print axioms minimal
end Seven
