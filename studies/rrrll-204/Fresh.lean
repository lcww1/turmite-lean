import Motion
open Finset
namespace WordAnt.Discount
open Sharp RoomBound
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {n : ℕ} [NeZero n]

/-- At the first visit to a room only the entry corner is marked. -/
def Fresh (W : Word n) (s : State n) : Prop :=
  ajar W s (loc s.site s.dir 0 1) = true ∧
  ajar W s (loc s.site s.dir 0 0) = false ∧
  ajar W s (loc s.site s.dir 1 0) = false ∧
  ajar W s (loc s.site s.dir 1 1) = false

def Deep (S : Set Site) (s : State n) : Prop :=
  ∀ k : Pos, slot s.site s.dir (acrossSlot k).1 (acrossSlot k).2 ∈ S

def checkLow (r : Row) : Bool :=
  Nat.ble 90 r.c || has r.known 16649 || has r.known 16651 ||
    has r.known 16642 || has r.known 17154 || has r.known 17162 ||
    has r.known 16125 || has r.known 17149 || has r.known 17165 || has r.known 16141

theorem low {W : Word n} {s : State n} {r : Row} {S : Set Site}
    (tested : checkLow r = true)
    (h : ∀ w ∈ r.known, Says W s S s.site s.dir w)
    (fresh : Fresh W s) (deep : Deep S s) : 90 ≤ r.c := by
  rcases fresh with ⟨d,a,b,c⟩
  simp only [checkLow,Bool.or_eq_true] at tested
  rcases tested with ((((((((t|t)|t)|t)|t)|t)|t)|t)|t)|t
  · exact Nat.le_of_ble_eq_true t
  · have m : On W s (loc s.site s.dir 0 1) 1 := (h _ (has_mem t)).1 (by decide)
    simp [On,Mark,d] at m
  · have m : On W s (loc s.site s.dir 0 1) 3 := (h _ (has_mem t)).1 (by decide)
    simp [On,Mark,d] at m
  · have m : On W s (loc s.site s.dir 0 0) 2 := (h _ (has_mem t)).1 (by decide)
    simp [On,Mark,a] at m
  · have m : On W s (loc s.site s.dir 1 0) 2 := (h _ (has_mem t)).1 (by decide)
    simp [On,Mark,b] at m
  · have m : On W s (loc s.site s.dir 1 1) 2 := (h _ (has_mem t)).1 (by decide)
    simp [On,Mark,c] at m
  · exact absurd (deep .a) ((h _ (has_mem t)).2.2 rfl)
  · exact absurd (deep .b) ((h _ (has_mem t)).2.2 rfl)
  · exact absurd (deep .c) ((h _ (has_mem t)).2.2 rfl)
  · exact absurd (deep .d) ((h _ (has_mem t)).2.2 rfl)

theorem unseen (W : Word n) (he : Even (lefts W n)) (s : State n) (zero : ∀ z, s.phase z = 0)
    (v : Site) (cv : col v = col (roomAt W s 0))
    (t : ℕ) (away : ∀ u ≤ t, roomAt W s u ≠ v) (z : Site) (hz : Corner z v) :
    ajar W (run W s t) z = false := by
  induction t with
  | zero => exact ajar_zero (zero _)
  | succ t ih =>
    have m := ih fun u hu => away u (by omega)
    rw [run,ajar_step W he]
    by_cases eq : z = (run W s t).site
    · subst z
      have nl : W ((run W s t).phase (run W s t).site) ≠ .L := by
        intro a
        have c := corner_same (show Corner (run W s t).site (roomAt W s t) from corner_room _ _)
          hz ((col_roomAt W s t).trans cv.symm)
        apply away (t+1) le_rfl
        rw [roomAt_succ,ite_eq_left (show letterAt W s t = .L from a)]
        rcases c with c|c
        · exact absurd (by exact c.symm) (away t (by omega))
        · exact c.symm
      simp [nl,m]
    · simp [eq,m]

theorem freshAt (W : Word n) (he : Even (lefts W n)) (s : State n) (zero : ∀ z, s.phase z = 0)
    (t : ℕ) (away : ∀ u ≤ t, roomAt W s u ≠ roomAt W s (t+1)) :
    Fresh W (run W s (t+1)) := by
  have a : W ((run W s t).phase (run W s t).site) = .L := by
    by_contra bad
    apply away t le_rfl
    rw [roomAt_succ,ite_eq_right (show letterAt W s t ≠ .L from bad)]
  let y := (run W s (t+1)).site
  let f := (run W s (t+1)).dir
  have e : corner y f .d = (run W s t).site := by
    unfold y f
    rw [run,step_site,step_dir,a]
    exact enter_site _
  have all (k : Pos) : ajar W (run W s (t+1)) (corner y f k) =
      if k = .d then true else false := by
    have cc : Corner (corner y f k) (roomAt W s (t+1)) := by
      change Corner (corner y f k) (rightRoom y f)
      rw [← room_corner y f k]
      exact corner_room _ _
    have pre := unseen W he s zero _ (col_roomAt W s (t+1)) t away _ cc
    have eq : corner y f k = (run W s t).site ↔ k = .d :=
      ⟨fun b => corner_inj (b.trans e.symm),fun b => b ▸ e⟩
    rw [show run W s (t+1) = step W (run W s t) from rfl,ajar_step W he]
    by_cases b : k = .d
    · rw [pre,ite_eq_left b,eq.mpr b];simp [a]
    · have n := mt eq.mp b
      simp [n, pre,b]
  exact ⟨all .d, all .a, all .b, all .c⟩
end WordAnt.Discount
