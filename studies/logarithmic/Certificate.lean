module
public import Transfer
@[expose] public section

/- One finite certificate per literal word. The periodic tables annotate
   the symbol read *before* a turn. No table can alter the Atlas walk. -/
namespace Audit
structure Table where
  word : String
  labels : List Nat
  leftRun : List Nat
  rightRun : List Nat

def lookup (e : Table) (xs : List Nat) (n : Nat) :=
 (xs[n % e.word.toList.length]?).getD 99

def row (e : Table) (n : Nat) : Prop :=
 let f := lookup e e.labels
 let a := lookup e e.leftRun
 let b := lookup e e.rightRun
 f n < 5 ∧
 (f (n+1) = (f n+1)%5 ∨ (f n = 0 ∧ f (n+1) = 0)) ∧
 a n < 16 ∧ b n < 16 ∧
 (f n < 3 → a n < a (n+1)) ∧ (3 ≤ f n → b n < b (n+1)) ∧
 (e.word.toList[n % e.word.toList.length]? = some 'L' ↔ f n < 3)

instance (e : Table) (n : Nat) : Decidable (row e n) := by unfold row; dsimp; infer_instance

def Valid (e : Table) :=
 (0 < e.word.toList.length ∧ ∀ x ∈ e.word.toList, x = 'L' ∨ x = 'R') ∧
 lookup e e.labels 0 = 0 ∧ ∀ i : Fin e.word.toList.length, row e i.val

instance (e : Table) : Decidable (Valid e) := by unfold Valid; infer_instance

theorem liftRow {e : Table} (h : Valid e) (n : Nat) : row e n := by
 have a := h.2.2 ⟨n % e.word.toList.length, Nat.mod_lt _ h.1.1⟩
 simpa only [row,lookup,Nat.mod_mod,Nat.mod_add_mod] using a

theorem checked (e : Table) (h : Valid e) : Atlas.Growth e.word := by
 have z := liftRow h
 letI : Ant.Clock := {
   label := lookup e e.labels
   start := h.2.1
   bound := fun n => (z n).1
   next := fun n => (z n).2.1
   a := lookup e e.leftRun
   b := lookup e e.rightRun
   smallA := fun n => (z n).2.2.1
   smallB := fun n => (z n).2.2.2.1
   incA := fun n => (z n).2.2.2.2.1
   incB := fun n => (z n).2.2.2.2.2.1 }
 exact Transfer.grow h.1 (fun n => (z n).2.2.2.2.2.2)

#print axioms checked
end Audit
