import EntryCut
namespace WordAnt.Interior
open Sharp Discount
set_option autoImplicit false
set_option maxHeartbeats 2400000

def FullWall (S : Set Site) (y : Site) (d : Dir) (side : Bool) : Prop :=
  Wall S y d side ∧ ∀ i j : ℤ, (i+j)%2 = 0 → (if side then 0 ≤ i else j ≤ 0) → slot y d i j ∈ S

theorem completeWall {n : ℕ} [NeZero n] (W : Word n) (s : State n) (t : ℕ)
    (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool) (j : ℕ)
    (a : W ((run W s t).phase (run W s t).site) = .L)
    (out : roomAt W s t ∉ beyond f pos (roomAt W s 0) j)
    (yes : roomAt W s (t+1) ∈ beyond f pos (roomAt W s 0) j) :
    ∃ side, FullWall (beyond f pos (roomAt W s 0) j) (run W s (t+1)).site (run W s (t+1)).dir side := by
  have o : ¬ (j : ℤ) < height f pos (roomAt W s 0) (roomAt W s t) :=
    fun b => out ⟨b,col_roomAt W s t⟩
  have y : (j : ℤ) < height f pos (roomAt W s 0) (roomAt W s (t+1)) := yes.1
  have same : col (roomAt W s (t+1)) = col (roomAt W s 0) := col_roomAt _ _ _
  generalize roomAt W s 0 = h at o y same ⊢
  unfold roomAt at o y same
  rw [run, step_site, step_dir, a] at y same ⊢
  generalize (run W s t).site = z at o y same ⊢
  generalize (run W s t).dir = d at o y same ⊢
  have no (v : Site) (hv : height f pos h v ≤ j) : v ∉ beyond f pos h j :=
    fun u => (not_lt.mpr hv) u.1
  have fill (v : Site) (hv : (j : ℤ) < height f pos h v) (cv : col v = col h) :
      v ∈ beyond f pos h j := ⟨hv,cv⟩
  rcases axis with rfl|rfl <;> cases d <;> cases pos <;>
    first | (use true; constructor
             · intro i k b; apply no; simp only [slot,loc,along,ahead,turn,rightRoom,
                height,ite_true,Bool.false_eq_true,ite_false] at b o y ⊢; omega
             · intro i k parity b; apply fill <;> simp only [slot,loc,along,ahead,turn,rightRoom,
                height,col,ite_true,Bool.false_eq_true,ite_false] at b o y same ⊢ <;> omega)
          | (use false; constructor
             · intro i k b; apply no; simp only [slot,loc,along,ahead,turn,rightRoom,
                height,ite_true,Bool.false_eq_true,ite_false] at b o y ⊢; omega
             · intro i k parity b; apply fill <;> simp only [slot,loc,along,ahead,turn,rightRoom,
                height,col,ite_true,Bool.false_eq_true,ite_false] at b o y same ⊢ <;> omega)

def fitsFull (side : Bool) (v w : ℕ) : Bool :=
  fits side v w || (Nat.beq (w%8) 4 && Nat.beq ((w/512+w/8%64)%2) 0 &&
    (bif side then Nat.ble 32 (w/512) else Nat.ble (w/8%64) 32))

end WordAnt.Interior
