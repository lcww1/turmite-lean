import FaceA
import FaceB
import FaceD
import Proof
namespace FirstFifth
theorem resultA : Valid fa := certified oka (by decide +kernel)
theorem resultB : Valid fb := certified okb (by decide +kernel)
theorem resultD : Valid fd := certified okd (by decide +kernel)
#print axioms resultA
#print axioms resultB
#print axioms resultD

-- Record actual internal arrivals on visits one and five separately.
abbrev Counts := Nat → Nat
def mark (m t r : Nat) : Nat := if m != 4 && t == r then 1 else 0
inductive Walk (f : Face) : Nat → Counts → Counts → Nat → Counts → Counts → Prop
 | start : Walk f 4 (fun _ => 0) (fun _ => 0) 0 (fun _ => 0) (fun _ => 0)
 | step {m t u d a b i} : Walk f m t u d a b → i < 4 → (m = 4 ∨ m = i) →
    Walk f (turn m i (t i)) (addAt t i 1) (addAt u (reg f i) (cost m (t i)))
      ((d+diff f m i (t i))%4) (addAt a i (mark m (t i) 0)) (addAt b i (mark m (t i) 4))

def total (f : Face) (a b : Counts) :=
  match f with
  | .a => b 2
  | .b => b 0 + a 1 + a 3
  | .d => a 1 + a 3

theorem increments (f m i t a b) (hi : i < 4) :
    total f (addAt a i (mark m t 0)) (addAt b i (mark m t 4)) =
      total f a b + pay f m i t := by
  have g : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases g with h|h|h|h <;> subst i <;> cases f <;>
    simp [total,mark,addAt,pay,focus,fa,fb] <;> omega

theorem project {f m t u d a b} (h : Walk f m t u d a b) :
    Reach f m t u d (total f a b) := by
  induction h with
  | start => cases f <;> exact Reach.start
  | step _ hi hm ih =>
    rw [increments _ _ _ _ _ _ hi]
    exact Reach.step ih hi hm

def Complete (f : Face) (a b : Counts) :=
  ∃ t u d, Walk f 4 t u d a b ∧ (∀ j, j < 4 → u j ≤ cap f j) ∧ Target f t d

theorem score {f a b} (h : Complete f a b) (v : Valid f) :
    total f a b = if f == fa then 0 else 1 := by
  obtain ⟨_,_,_,w,hc,ht⟩ := h
  exact v _ _ _ _ (project w) hc ht

theorem impossible {a p b q c r : Counts}
    (A : Complete fa a p) (B : Complete fb b q) (D : Complete fd c r)
    (fifth : p 2 + q 0 = 1) (first13 : b 1 + c 3 = 1) (first31 : b 3 + c 1 = 1) : False := by
  have x : p 2 = 0 := score A resultA
  have y : q 0 + b 1 + b 3 = 1 := score B resultB
  have z : c 1 + c 3 = 1 := score D resultD
  omega

#print axioms impossible
end FirstFifth
