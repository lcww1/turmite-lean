import Cycles

/-!
Derive the exclusion from exact boxes in the seeded physical walker.
Each cycle begins west of zero and visits its eastern extremum. A unit
step cannot skip column zero. Use the library's widening theorem.
-/
namespace TurmiteLean.Highways.PreparedLRLL

private theorem step_bound (t : Nat) :
    (path (t+1)).cell.1 ≤ (path t).cell.1 + 1 := by
  change (Memory.pos lrll seed (t+1)).1 ≤ (Memory.pos lrll seed t).1 + 1
  rw [Memory.next_pos]
  cases Memory.dir lrll seed (t+1) <;> simp only [neighbour] <;> omega

private theorem crosses (a i : Nat) (left : (path a).cell.1 < 0)
    (right : 0 ≤ (path (a+i)).cell.1) :
    ∃ t ≥ a, t ≤ a+i ∧ (path t).cell.1 = 0 := by
  induction i with
  | zero => simp only [Nat.add_zero] at right; omega
  | succ i ih =>
    rw [← Nat.add_assoc] at right ⊢
    by_cases h : 0 ≤ (path (a+i)).cell.1
    · obtain ⟨t,ht,le,eq⟩ := ih h
      exact ⟨t,ht,by omega,eq⟩
    · have := step_bound (a+i)
      exact ⟨a+i+1, by omega, Nat.le_refl _, by omega⟩

theorem crossings (b : Nat) : ∃ t ≥ b, (path t).cell.1 = 0 := by
  obtain ⟨i,_,he⟩ := (half_open b).east
  unfold site at he
  have h : (path (tick b)).cell.1 < 0 := by rw [(entrance b).1]; simp only; omega
  obtain ⟨t,ht,_,eq⟩ := crosses (tick b) i h (by omega)
  exact ⟨t, by unfold tick at ht; omega, eq⟩

theorem excursions (b : Nat) (x : Int) : ∃ t ≥ b, x < (path t).cell.1 := by
  obtain ⟨i,_,he⟩ := (half_open (b+x.toNat)).east
  unfold site at he
  exact ⟨tick (b+x.toNat)+i, by unfold tick; omega, by omega⟩

theorem no_highway : ¬ TranslatedTail (fun t => (Memory.walk lrll seed t).cell) :=
  widening_excludes_translated_tail _ 0 crossings excursions

theorem no_fixed_lag : ¬ Memory.Highway lrll seed := by
  rintro ⟨s,p,d,hp,hd,h⟩
  apply no_highway
  apply translatedTail_of_lag _ s p d hp hd
  intro t ht
  simpa only [Memory.pos, Memory.shift, PrefixCertificate.shift,
    Int.natCast_one, Int.one_mul, Int.add_comm] using h t ht

end TurmiteLean.Highways.PreparedLRLL
