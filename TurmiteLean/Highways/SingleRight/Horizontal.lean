import TurmiteLean.Highways.SingleRight.Observe

/-! A second finite cover for the protected zone. For frames extending
west the column guard suffices. For frames extending east we verify an
upper bound on the width of every integer row, including both stacks. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Horizontal

open Compression
variable {m o n k : Nat} {z : Grid}

def short (k r : Nat) := Nat.beq (Nat.shiftRight r (Nat.mul 12 k)) 0

def narrow (z : Grid) (k : Nat) :=
  short k z.low && short k z.high && z.below.all (short k) && z.above.all (short k)

theorem empty (k : Nat) : short k 0 = true := by
  change Nat.beq (0 >>> (12*k)) 0 = true
  rw [Nat.shiftRight_eq_div_pow,Nat.zero_div]; rfl

theorem stack_short {l : List Nat} (a : l.all (short k) = true) (i : Nat) :
    short k (stack l i) = true := by
  by_cases h : i < l.length
  · simp only [stack,List.getElem?_eq_getElem h,Option.getD_some]
    exact List.all_eq_true.mp a _ (List.getElem_mem h)
  · simp only [stack,List.getElem?_eq_none (by omega : l.length ≤ i)]
    exact empty _

theorem row_short (a : narrow z k = true) (j : Int) : short k (row z j) = true := by
  simp only [narrow,Bool.and_eq_true] at a
  unfold row
  split
  · exact stack_short a.1.2 _
  split
  · exact a.1.1.1
  split
  · exact a.1.1.2
  exact stack_short a.2 _

theorem no_digit {r i : Nat} (a : short k r = true) (ge : k ≤ i) (m : Nat) :
    read m r i = m := by
  change Nat.beq (r >>> (12*k)) 0 = true at a
  rw [Nat.beq_eq] at a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
  change ((r >>> (12*(k+j))) % 4096) ^^^ m = m
  rw [Nat.mul_add,Nat.shiftRight_add,a,Nat.shiftRight_eq_div_pow,Nat.zero_div,
    Nat.zero_mod,Nat.zero_xor]

def enough (z : Grid) (F : Frame) (o n : Nat) :=
  match F.north with
  | .north => narrow z (F.base.1+n+o+1).toNat
  | .east => narrow z (F.base.1+n-6+o+1).toNat
  | .south => decide (F.base.1 - n + o + 1 ≤ 0)
  | .west => decide (F.base.1 - n + 6 + o + 1 ≤ 0)

theorem far {F : Frame} {p : Cell} (b : band p) (h : enough z F o n = true)
    (ne : p ∉ strip n) (m : Nat) : (decode m o z).symbols (F.place p) = 0 := by
  have gt : ¬p.1 ≤ n := fun le => ne (inside_strip b le)
  unfold band at b
  have e : dist m o z (F.place p) = m := by
    simp only [dist]
    split
    · rfl
    · rename_i nonneg
      cases F with
      | mk base dir =>
        cases dir <;> simp only [enough,decide_eq_true_eq,Frame.place] at h nonneg ⊢
        · exact no_digit (row_short h _) (by omega) _
        · exact no_digit (row_short h _) (by omega) _
        · omega
        · omega
  simp [decode,e,colour]

def observe (w : Compression.Reading) (n o : Nat) (z : Grid) : Bool :=
  let s := decode (w.n-2) o z
  let cells := if w.other then Second.area else patch
  decide (z.clock = w.time ∧ s.cell = w.frame.base ∧ s.heading = w.heading) &&
  (cells.map (fun p => s.symbols (w.frame.place p)) == w.colours) &&
  enough z w.frame o n &&
  (strip n).all (fun p =>
    if w.other then decide (Second.zone p → p ∉ Second.area → s.symbols (w.frame.place p) = 0)
    else decide (Front p → p ∉ patch → s.symbols (w.frame.place p) = 0))

theorem observed (w : Compression.Reading)
    (runEq : orbit (word (w.n-2)) z.clock = decode (w.n-2) o z)
    (ok : observe w n o z = true) : w.Recorded := by
  simp only [observe,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨time,pos,face⟩,vals⟩,len⟩,clear⟩ := ok
  unfold Compression.Reading.Recorded
  rw [← time,runEq]
  cases h : w.other
  · simp only [h,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at vals clear
    refine ⟨pos,face,vals,?_⟩
    intro p hp out
    by_cases ne : p ∈ strip n
    · exact clear p ne hp out
    have b : band p := by unfold band; unfold Front at hp; omega
    exact far b len ne _
  · simp only [h,↓reduceIte,decide_eq_true_eq] at vals clear
    refine ⟨pos,face,vals,?_⟩
    intro p hp out
    by_cases ne : p ∈ strip n
    · exact clear p ne hp out
    have b : band p := by
      unfold band
      unfold Second.zone Second.lower at hp
      repeat' split at hp <;> try omega
    exact far b len ne _

theorem confirm (w : Compression.Reading) (o n steps : Nat) {z : Grid}
    (hm : w.n-2+1 < 4096) (cert : iterate (w.n-2) steps (start o) = z)
    (ok : z.ok = true) (test : observe w n o (finish (w.n-2) z) = true) :
    w.Recorded :=
  observed w (replay hm cert ok) test

end TurmiteLean.Highways.SingleRight.KernelMachine.Horizontal
