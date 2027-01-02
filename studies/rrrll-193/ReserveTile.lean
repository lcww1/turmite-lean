import TrackTiles

/- At most one tile changes per step. Sum only over the finite set of indices in the prefix. -/
open Finset AtlasBridge.Boundary
namespace WordAnt.Ridge
open Discount Classical RoomBound Stripes
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {D : ℕ} {f : Site → ℤ} {pos : Bool} {s : State 5} {t : ℕ} {z : Site} {d : Dir}

noncomputable def total (I : Finset ℤ) (z : Site) (d : Dir) (w : State 5) : ℤ :=
  (∑ i ∈ I, cash z d i w) + held z d w

theorem collectStep (F : Frame D f pos s t z d) (u : ℕ) (ut : u < t)
    (v : ∀ i, valid z d i (run RRRLL s u)) :
    let w := run RRRLL s u
    let I := tiles s t z d
    (∀ i, valid z d i (step RRRLL w)) ∧
    total I z d (step RRRLL w) + (if w.site = z then 94 else 0) ≤
      total I z d w + (if (D:ℤ) < level f pos (roomAt RRRLL s 0) w.site
        then charge (letterAt RRRLL s u) else 0) := by
  intro w I
  by_cases hi : (D:ℤ) < level f pos (roomAt RRRLL s 0) w.site
  · rw [ite_eq_left hi]
    obtain ⟨i,p⟩ := (owned F u ut.le).mp hi
    have mem : i ∈ I := included ut.le p
    have other (j : ℤ) (ne : j ≠ i) : ¬inside z d j w.site := fun q => ne (disjoint q p)
    obtain ⟨vi,ci⟩ := walk F u ut i p (v i)
    constructor
    · intro j
      by_cases h : j = i
      · exact h.symm ▸ vi
      · exact (idle (s := w) (other j h)).1.mpr (v j)
    have rest : ∑ j ∈ I.erase i, cash z d j (step RRRLL w) =
        ∑ j ∈ I.erase i, cash z d j w :=
      sum_congr rfl fun j hj => (idle (s := w) (other j (mem_erase.mp hj).1)).2.1
    unfold total
    rw [← add_sum_erase I _ mem,← add_sum_erase I (fun j => cash z d j w) mem,rest]
    change cash z d i (step RRRLL w) ≤ cash z d i w + charge (letterAt RRRLL s u) +
      held z d w - held z d (step RRRLL w) - (if w.site = z then 94 else 0) at ci
    omega
  · rw [ite_eq_right hi]
    have no (i : ℤ) : ¬inside z d i w.site := fun q => hi ((owned F u ut.le).mpr ⟨i,q⟩)
    have ne : w.site ≠ z := fun e => no 0 (.inr (.inr (.inl (e.trans (central z d).symm))))
    refine ⟨fun i => (idle (s := w) (no i)).1.mpr (v i),?_⟩
    have rest : ∑ j ∈ I, cash z d j (step RRRLL w) =
        ∑ j ∈ I, cash z d j w :=
      sum_congr rfl fun j _ => (idle (s := w) (no j)).2.1
    simp only [total,rest,held,step_site,step_dir,(noTip no _).1,(noTip no _).2,ite_eq_right ne,add_zero,le_refl]

theorem deposit (F : Frame D f pos s t z d) (hd : 1 ≤ D) (u : ℕ) (ut : u ≤ t) :
    (∀ i, valid z d i (run RRRLL s u)) ∧
    total (tiles s t z d) z d (run RRRLL s u) + 94 * (visits RRRLL s u z : ℤ) +
      62 * (countAt f pos s u D : ℤ) ≤ 26 * (volumeAt f pos s u D : ℤ) := by
  induction u with
  | zero =>
    have no := initial F hd
    have zero (i : ℤ) : valid z d i s ∧ cash z d i s = 0 := by
      simp only [valid,cash,F.zero,(outMode (no i) _).1]
      cases zone i <;> decide
    exact ⟨fun i => (zero i).1,by
      simp [run,total,fun i => (zero i).2,held,(noTip no _).1,visits,volumeAt,both,countAt,switches]⟩
  | succ u ih =>
    obtain ⟨v,p⟩ := ih (by omega)
    obtain ⟨nv,c⟩ := collectStep F u ut v
    refine ⟨nv,?_⟩
    obtain ⟨av,ac⟩ := addBand f F.axis pos s u D
    rw [visits_succ,av,ac,show run RRRLL s (u+1) = step RRRLL (run RRRLL s u) from rfl]
    unfold charge at c
    clear av ac
    by_cases e : (D:ℤ) < level f pos (roomAt RRRLL s 0) (run RRRLL s u).site <;>
      by_cases l : letterAt RRRLL s u = .L <;>
          simp only [e,l,and_true,and_false,ite_true,ite_false] at c ⊢ <;> split_ifs at c ⊢ <;> omega

theorem twoLines (F : Frame D f pos s t z d) (hd : 1 ≤ D) :
    336 + 62 * countAt f pos s (t+1) D ≤ 26 * volumeAt f pos s (t+1) D := by
  have g := (deposit F hd t le_rfl).2
  have p : inside z d 0 (run RRRLL s t).site :=
    .inr (.inr (.inl (F.site.trans (central z d).symm)))
  have mem : 0 ∈ tiles s t z d := included le_rfl p
  have hold : held z d (run RRRLL s t) = 0 := by
    rw [held,F.site,F.dir]
    cases d <;> simp [tip,turn]
  have m : mode z d 0 z d = 2 := by cases d <;> simp [mode,turn,central]
  have mid : 90 ≤ cash z d 0 (run RRRLL s t) := by
    rw [cash,F.site,F.dir,m]
    exact topValue _ _
  have rem : 0 ≤ ∑ i ∈ (tiles s t z d).erase 0, cash z d i (run RRRLL s t) := by
    apply sum_nonneg
    intro i hi
    exact (idle (s := run RRRLL s t) (fun q => (mem_erase.mp hi).1 (disjoint q p))).2.2
  rw [F.count,total,hold,← add_sum_erase _ _ mem] at g
  have hi := (owned F t le_rfl).mpr ⟨0,p⟩
  obtain ⟨av,ac⟩ := addBand f F.axis pos s t D
  rw [av,ac,ite_eq_left hi,ite_eq_left (And.intro hi F.last)]
  omega
end WordAnt.Ridge
