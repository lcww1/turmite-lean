import FaceA
import FaceD
import Proof
namespace Opposite
theorem resultA : Valid fa := certified oka (by decide +kernel)
theorem resultD : Valid fd := certified okd (by decide +kernel)
#print axioms resultA
#print axioms resultD

-- Record exterior sixth arrivals individually with unbounded visit counts.
abbrev Counts := Nat → Nat
def mark (m t : Nat) : Nat := if m == 4 && t == 5 then 1 else 0
inductive Walk (f : Face) : Nat → Counts → Counts → Nat → Counts → Prop
 | start : Walk f 4 (fun _ => 0) (fun _ => 0) 0 (fun _ => 0)
 | step {m t u d a i} : Walk f m t u d a → i < 4 → (m = 4 ∨ m = i) →
    Walk f (turn m i (t i)) (addAt t i 1) (addAt u i (cost m (t i)))
      ((d+diff f m i (t i))%4) (addAt a i (mark m (t i)))

theorem project {f m t u d a} (h : Walk f m t u d a) :
    Reach f m t u d (a 0 + a 2) := by
  induction h with
  | start => exact .start
  | @step m t u d a i _ hi hm ih =>
    have r := Reach.step ih hi hm
    have e : addAt a i (mark m (t i)) 0 + addAt a i (mark m (t i)) 2 =
        a 0 + a 2 + pay f m i (t i) := by
      have g : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases g with v|v|v|v <;> subst i <;> simp [addAt,mark,pay] <;> omega
    rw [e]
    exact r

def Complete (f : Face) (a : Counts) :=
  ∃ t u d, Walk f 4 t u d a ∧ (∀ j, j < 4 → u j ≤ cap f j) ∧ Target f t d

theorem score {f a} (h : Complete f a) (v : Valid f) :
    a 0 + a 2 ≤ if f == fa then 0 else 1 := by
  obtain ⟨_,_,_,w,hc,ht⟩ := h
  exact v _ _ _ _ (project w) hc ht

theorem impossible {a b c} (A : Complete fa a) (B : Complete fd b) (C : Complete fa c)
    (l : a 2 + b 0 = 1) (r : b 2 + c 0 = 1) : False := by
  have x : a 0 + a 2 ≤ 0 := score A resultA
  have y : b 0 + b 2 ≤ 1 := score B resultD
  have z : c 0 + c 2 ≤ 0 := score C resultA
  omega

#print axioms impossible
end Opposite
