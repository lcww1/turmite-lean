import TurmiteLean.Highways.SingleRight.GridSound
import TurmiteLean.Highways.SingleRight.Measurements

/-! Reducing infinite clear-ahead tests to the two actual row stack lengths. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine

open Compression

variable {m o n : Nat} {z : Grid}

theorem outside (m o : Nat) (z : Grid) (p : Cell)
    (h : p.2-z.y < -(z.below.length : Int) ∨ p.2-z.y > (z.above.length : Int)+1) :
    (decode m o z).symbols p = 0 := by
  have empty : row z (p.2-z.y) = 0 := by
    rcases h with low | high
    · simp only [row,show p.2-z.y<0 by omega,↓reduceIte,stack,
        List.getElem?_eq_none (by omega : z.below.length ≤ (-1-(p.2-z.y)).toNat)]
      rfl
    · simp only [row,show ¬p.2-z.y<0 by omega,show p.2-z.y≠0 by omega,
        show p.2-z.y≠1 by omega,↓reduceIte,stack,
        List.getElem?_eq_none (by omega : z.above.length ≤ (p.2-z.y-2).toNat)]
      rfl
  have r (j : Nat) : read m 0 j = m := by
    change ((0 >>> (12*j)) % 4096) ^^^ m = m
    rw [Nat.shiftRight_eq_div_pow,Nat.zero_div,Nat.zero_mod,Nat.zero_xor]
  simp [decode,dist,empty,r,colour]

def band (p : Cell) : Prop :=
  -5 ≤ p.1 ∧ -6 ≤ p.2-p.1 ∧ p.2-p.1 ≤ 6

def strip (n : Nat) : List Cell :=
  (List.range (n+6)).flatMap fun (i : Nat) =>
    (List.range 13).map fun (j : Nat) => ((i : Int)-5,(i : Int)-5+((j : Int)-6))

theorem inside_strip {p : Cell} (b : band p) (h : p.1 ≤ n) : p ∈ strip n := by
  unfold band at b
  simp only [strip,List.mem_flatMap,List.mem_range,List.mem_map]
  exact ⟨(p.1+5).toNat,by omega,(p.2-p.1+6).toNat,by omega,by apply Prod.ext <;> dsimp <;> omega⟩

def longEnough (z : Grid) (F : Frame) (n : Nat) : Bool :=
  match F.north with
  | .north => decide (F.base.2 + n - 6 - z.y ≥ (z.above.length : Int)+1)
  | .west => decide (F.base.2 + n - z.y ≥ (z.above.length : Int)+1)
  | .south => decide (F.base.2 - n + 6 - z.y ≤ -(z.below.length : Int))
  | .east => decide (F.base.2 - n - z.y ≤ -(z.below.length : Int))

theorem beyond {F : Frame} {p : Cell} (b : band p) (h : longEnough z F n = true)
    (ne : p ∉ strip n) (m o : Nat) : (decode m o z).symbols (F.place p) = 0 := by
  have gt : ¬p.1 ≤ n := fun hp => ne (inside_strip b hp)
  unfold band at b
  apply outside
  cases F with
  | mk base dir => cases dir <;> simp only [longEnough,decide_eq_true_eq,Frame.place] at h ⊢ <;> omega

def observe (w : Compression.Reading) (n o : Nat) (z : Grid) : Bool :=
  let s := decode (w.n-2) o z
  let cells := if w.other then Second.area else patch
  decide (z.clock = w.time ∧ s.cell = w.frame.base ∧ s.heading = w.heading) &&
  (cells.map (fun p => s.symbols (w.frame.place p)) == w.colours) &&
  longEnough z w.frame n &&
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
    exact beyond b len ne _ _
  · simp only [h,↓reduceIte,decide_eq_true_eq] at vals clear
    refine ⟨pos,face,vals,?_⟩
    intro p hp out
    by_cases ne : p ∈ strip n
    · exact clear p ne hp out
    have b : band p := by
      unfold band
      unfold Second.zone Second.lower at hp
      repeat' split at hp <;> try omega
    exact beyond b len ne _ _

theorem confirm (w : Compression.Reading) (o n steps : Nat) {z : Grid}
    (hm : w.n-2+1 < 4096) (cert : iterate (w.n-2) steps (start o) = z)
    (ok : z.ok = true) (test : observe w n o (finish (w.n-2) z) = true) :
    w.Recorded :=
  observed w (replay hm cert ok) test

end TurmiteLean.Highways.SingleRight.KernelMachine
