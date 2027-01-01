import Check
import SharpFollow

open WordAnt
namespace WordAnt.Sharp

theorem sound : Sound look := by
  intro i r h
  exact nth_good (Blocks.get_all rfl blocks_good _ _) h

theorem entries : Entry look := by
  refine ⟨⟨213, _, rfl, ?_, rfl⟩, ⟨399, _, rfl, ?_, rfl⟩, ⟨398, _, rfl, ?_, rfl⟩⟩ <;>
    decide +kernel

def hasReserve (l : List Row) := l.all (fun r => Nat.ble 56 r.c)

theorem reserve_all : blocks.all hasReserve = true := by decide +kernel

theorem reserve : Reserve look := by
  intro i r hr
  have k := Blocks.get_all (p := hasReserve) rfl reserve_all 2048 (i/16)
  unfold hasReserve at k
  have aux {l : List Row} {j : ℕ} (h : nth l j = some r) : r ∈ l := by
    induction l generalizing j with
    | nil => simp [nth] at h
    | cons u l ih =>
      cases j with
      | zero => simp only [nth, Option.some.injEq] at h; subst u; exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem _ (ih h)
  exact Nat.le_of_ble_eq_true ((List.all_eq_true.mp k) r (aux (j := i%16) hr))

theorem price_bound : RoomBound.Ticket := ticket reserve sound entries

end WordAnt.Sharp

namespace RoomBound

/-- Maximum displacement of the right room over the whole prefix, including time zero. -/
theorem room449 (x : Site) (d : Dir) (T : ℕ) (hT : T ≤ 10^12) :
    reach RRRLL (blank 5 x d) T ≤ 449 :=
  bound Sharp.price_bound _ (fun _ => rfl) T hT

/-- The requested bound as a direct corollary. -/
theorem room461 (x : Site) (d : Dir) :
    reach RRRLL (blank 5 x d) (10^12) ≤ 461 :=
  (room449 x d _ le_rfl).trans (by decide)

/-- Head displacement in either coordinate, relative to its initial site. -/
theorem head450 (x : Site) (d : Dir) (t : ℕ) (ht : t ≤ 10^12) :
    distInf (run RRRLL (blank 5 x d) t).site x ≤ 450 := by
  let s := blank 5 x d
  have k : distInf (roomAt RRRLL s t) (roomAt RRRLL s 0) ≤ 449 :=
    (Finset.le_sup (f := fun u => distInf (roomAt RRRLL s u) (roomAt RRRLL s 0))
      (Finset.self_mem_range_succ t)).trans (room449 x d t ht)
  have pre : Corner x (roomAt RRRLL s 0) := corner_room x d
  have post : Corner (run RRRLL s t).site (roomAt RRRLL s t) := corner_room _ _
  change distInf (run RRRLL s t).site x ≤ 450
  simp only [Corner,distInf] at *
  omega

end RoomBound

#print axioms WordAnt.Sharp.blocks_good
#print axioms WordAnt.Sharp.price_bound
#print axioms RoomBound.room449
#print axioms RoomBound.room461
#print axioms RoomBound.head450
