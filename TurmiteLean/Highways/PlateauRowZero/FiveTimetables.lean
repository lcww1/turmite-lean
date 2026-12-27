import TurmiteLean.Highways.PlateauRowZero.FirstDeparture

/-!
# The five timetables of a general half-edge

For odd returns `u < v` of the blank LLRR start with equal return data (`BlankReturnDataEq u v`), least single-pass
offset `ρ` and `v ≤ u + ρ + 8`, let `p` be any lattice half-edge with label difference one that lies on the origin
curve of lap `v − 1`.

* `five_timetables`: if, in the case `v = u + ρ + 8`, `p` is not used on lap `v − 7`, then one of five lists gives all
  the offsets `v − t`, `u ≤ t < v`, of the laps `t` that use `p`.
* `five_timetables_gap_seven`: at `v = u + ρ + 7` this holds without the extra absence.
* `five_timetables_gap_eight_iff`: at `v = u + ρ + 8` it is equivalent to the extra absence.

**Route.** The counter of `p` is even at `u`, is unchanged up to `v − 6` because no lap in `[u, v − 6)` uses `p`, and is
even at `v − 1`. A use at lap `t` raises the counter by one and requires it to have the parity of `t` beforehand; the
case split over the last six laps leaves five words.

**Not claimed**: that any list is attained, that a list has a unique realisation, or that the absence at `v − 7` holds
at gap eight. A use of another side of the cell of `p` is not a use of `p`.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap
open Classical

/-! ## Definitions -/

/-- `offsets` lists exactly the offsets `v − t` of the laps `t` in `[u, v)` whose origin curve contains `p`. -/
def EdgeTimetable (u v : Nat) (p : LatticeHalfEdge) (offsets : List Nat) : Prop :=
  ∀ t : Nat, u ≤ t → t < v →
    (OnGamma (lapIter t Parity.blank) p ↔ v - t ∈ offsets)

/-- One of the five lists is the timetable of `p` on the whole of `[u, v)`. -/
def FiveTimetables (u v : Nat) (p : LatticeHalfEdge) : Prop :=
  EdgeTimetable u v p [1] ∨
  EdgeTimetable u v p [5, 4, 1] ∨
  EdgeTimetable u v p [5, 2, 1] ∨
  EdgeTimetable u v p [3, 2, 1] ∨
  EdgeTimetable u v p [5, 4, 3, 2, 1]

/-! ## Helpers -/

/-- A use of `p` at lap `t` happens at a counter of the parity of `t`, and raises it by one. -/
private theorem count_use (t : Nat) (p : LatticeHalfEdge) (h : OnGamma (lapIter t Parity.blank) p) :
    countAt t p % 2 = t % 2 ∧ countAt (t + 1) p = countAt t p + 1 := by
  have s := countAt_step t p
  have e : ind t 0 p = 1 := (ind_one_iff t 0 p).mpr h
  exact ⟨countAt_mod_two_on_gamma t p h, by omega⟩

/-- A lap that does not use `p` leaves its counter fixed. -/
private theorem count_skip (t : Nat) (p : LatticeHalfEdge) (h : ¬ OnGamma (lapIter t Parity.blank) p) :
    countAt (t + 1) p = countAt t p := by
  have s := countAt_step t p
  have e : ind t 0 p = 0 := (ind_zero_iff t 0 p).mpr h
  omega

/-- The counter is unchanged over laps that do not use `p`. -/
private theorem count_const (u : Nat) (p : LatticeHalfEdge) :
    ∀ n : Nat, (∀ m, m < n → ¬ OnGamma (lapIter (u + m) Parity.blank) p) → countAt (u + n) p = countAt u p := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hz
    exact (count_skip (u + n) p (hz n (by omega))).trans (ih (fun m hm => hz m (by omega)))

/-- The abstract case split over six laps `w, …, w + 5` with `w` odd: from an even counter at `w`, and with a use at
`w + 5`, there is no use at `w` and the uses at `w + 1, …, w + 4` form one of five words. -/
private theorem five_words (w : Nat) (n : Nat → Nat) (P : Nat → Prop) (hw : w % 2 = 1)
    (h1 : ∀ t, P t → n t % 2 = t % 2 ∧ n (t + 1) = n t + 1) (h0 : ∀ t, ¬ P t → n (t + 1) = n t)
    (hn : n w % 2 = 0) (hL : P (w + 5)) :
    ¬ P w ∧
    ((¬ P (w + 1) ∧ ¬ P (w + 2) ∧ ¬ P (w + 3) ∧ ¬ P (w + 4)) ∨
     (P (w + 1) ∧ P (w + 2) ∧ ¬ P (w + 3) ∧ ¬ P (w + 4)) ∨
     (P (w + 1) ∧ ¬ P (w + 2) ∧ ¬ P (w + 3) ∧ P (w + 4)) ∨
     (¬ P (w + 1) ∧ ¬ P (w + 2) ∧ P (w + 3) ∧ P (w + 4)) ∨
     (P (w + 1) ∧ P (w + 2) ∧ P (w + 3) ∧ P (w + 4))) := by
  have a : ¬ P w := fun h => by have := (h1 w h).1; omega
  have e0 := h0 w a
  have e5 := (h1 (w + 5) hL).1
  have s : ∀ t, (P t ∧ n t % 2 = t % 2 ∧ n (t + 1) = n t + 1) ∨ (¬ P t ∧ n (t + 1) = n t) := fun t =>
    (Classical.em (P t)).elim (fun h => Or.inl ⟨h, h1 t h⟩) (fun h => Or.inr ⟨h, h0 t h⟩)
  have s1 : (P (w + 1) ∧ n (w + 1) % 2 = (w + 1) % 2 ∧ n (w + 2) = n (w + 1) + 1) ∨
      (¬ P (w + 1) ∧ n (w + 2) = n (w + 1)) := s (w + 1)
  have s2 : (P (w + 2) ∧ n (w + 2) % 2 = (w + 2) % 2 ∧ n (w + 3) = n (w + 2) + 1) ∨
      (¬ P (w + 2) ∧ n (w + 3) = n (w + 2)) := s (w + 2)
  have s3 : (P (w + 3) ∧ n (w + 3) % 2 = (w + 3) % 2 ∧ n (w + 4) = n (w + 3) + 1) ∨
      (¬ P (w + 3) ∧ n (w + 4) = n (w + 3)) := s (w + 3)
  have s4 : (P (w + 4) ∧ n (w + 4) % 2 = (w + 4) % 2 ∧ n (w + 5) = n (w + 4) + 1) ∨
      (¬ P (w + 4) ∧ n (w + 5) = n (w + 4)) := s (w + 4)
  refine ⟨a, ?_⟩
  rcases s1 with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;> rcases s2 with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
    rcases s3 with ⟨p3, q3⟩ | ⟨p3, q3⟩ <;> rcases s4 with ⟨p4, q4⟩ | ⟨p4, q4⟩ <;>
    first
      | (exfalso; omega)
      | simp [p1, p2, p3, p4]

/-- A list whose members are settled on the last six laps, and which has no offset above five, is a timetable. -/
private theorem timetable_of_six (u w : Nat) (p : LatticeHalfEdge) (l : List Nat)
    (hlow : ∀ t, u ≤ t → t < w → ¬ OnGamma (lapIter t Parity.blank) p) (hl : ∀ k, k ∈ l → k ≤ 5)
    (h0 : ¬ OnGamma (lapIter w Parity.blank) p)
    (h1 : OnGamma (lapIter (w + 1) Parity.blank) p ↔ 5 ∈ l)
    (h2 : OnGamma (lapIter (w + 2) Parity.blank) p ↔ 4 ∈ l)
    (h3 : OnGamma (lapIter (w + 3) Parity.blank) p ↔ 3 ∈ l)
    (h4 : OnGamma (lapIter (w + 4) Parity.blank) p ↔ 2 ∈ l)
    (h5 : OnGamma (lapIter (w + 5) Parity.blank) p ↔ 1 ∈ l) :
    EdgeTimetable u (w + 6) p l := by
  intro t hut htv
  by_cases hw : t ≤ w
  · have hn : ¬ OnGamma (lapIter t Parity.blank) p := by
      by_cases e : t = w
      · rw [e]; exact h0
      · exact hlow t hut (by omega)
    exact ⟨fun h => absurd h hn, fun h => absurd (hl _ h) (by omega)⟩
  · rcases (show t = w + 1 ∨ t = w + 2 ∨ t = w + 3 ∨ t = w + 4 ∨ t = w + 5 by omega) with
      rfl | rfl | rfl | rfl | rfl
    · rw [show w + 6 - (w + 1) = 5 by omega]; exact h1
    · rw [show w + 6 - (w + 2) = 4 by omega]; exact h2
    · rw [show w + 6 - (w + 3) = 3 by omega]; exact h3
    · rw [show w + 6 - (w + 4) = 2 by omega]; exact h4
    · rw [show w + 6 - (w + 5) = 1 by omega]; exact h5

/-! ## Target 1 -/

/-- **The five timetables**: a half-edge with label difference one, used on lap `v − 1` and, at gap eight, not used on
lap `v − 7`, has one of five timetables on `[u, v)`. The lists are necessary alternatives; none is claimed to occur. -/
theorem five_timetables (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8)
    (p : LatticeHalfEdge) (hd : labelDifference u v p = 1)
    (hL : OnGamma (lapIter (v - 1) Parity.blank) p)
    (h7 : v = u + ρ + 8 → ¬ OnGamma (lapIter (v - 7) Parity.blank) p) :
    FiveTimetables u v p := by
  have g6 := gap_six u v hu hv huv h
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 6 := ⟨v - 6, by omega⟩
  rw [show w + 6 - 1 = w + 5 by omega] at hL
  have hlow : ∀ t, u ≤ t → t < w → ¬ OnGamma (lapIter t Parity.blank) p := by
    intro t hut htw hp
    by_cases hr : t ≤ u + ρ
    · have z := labelDifference_zero_on_gamma u (w + 6) ρ hu hv h hρ (t - u) (by omega) p
        (by rw [show u + (t - u) = t by omega]; exact hp)
      rw [hd] at z
      exact parity_one_ne_zero z
    · exact h7 (by omega) (by rw [show w + 6 - 7 = t by omega]; exact hp)
  have hcu : countAt u p % 2 = 0 := by
    have dv := delta_val u (w + 6) p
    rw [hd] at dv
    have dv' : 1 = (countAt u p % 2 + countAt (w + 6) p % 2) % 2 := dv
    have c := count_use (w + 5) p hL
    have c2 : countAt (w + 6) p = countAt (w + 5) p + 1 := c.2
    omega
  have hcw : countAt w p % 2 = 0 := by
    have c := count_const u p (w - u) (fun m hm => hlow (u + m) (by omega) (by omega))
    rw [show u + (w - u) = w by omega] at c
    rw [c]; exact hcu
  obtain ⟨n0, hW⟩ := five_words w (fun t => countAt t p) (fun t => OnGamma (lapIter t Parity.blank) p) (by omega)
    (fun t => count_use t p) (fun t => count_skip t p) hcw hL
  have key := fun l => timetable_of_six u w p l hlow
  rcases hW with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact Or.inl (key _ (by simp) n0 (by simp [a]) (by simp [b]) (by simp [c]) (by simp [d]) (by simp [hL]))
  · exact Or.inr (Or.inl
      (key _ (by simp) n0 (by simp [a]) (by simp [b]) (by simp [c]) (by simp [d]) (by simp [hL])))
  · exact Or.inr (Or.inr (Or.inl
      (key _ (by simp) n0 (by simp [a]) (by simp [b]) (by simp [c]) (by simp [d]) (by simp [hL]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (key _ (by simp) n0 (by simp [a]) (by simp [b]) (by simp [c]) (by simp [d]) (by simp [hL])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (key _ (by simp) n0 (by simp [a]) (by simp [b]) (by simp [c]) (by simp [d]) (by simp [hL])))))

/-! ## Target 2 -/

/-- **Gap seven**: the five timetables follow from the common hypotheses alone. -/
theorem five_timetables_gap_seven (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 7)
    (p : LatticeHalfEdge) (hd : labelDifference u v p = 1)
    (hL : OnGamma (lapIter (v - 1) Parity.blank) p) :
    FiveTimetables u v p :=
  five_timetables u v hu hv huv h ρ hρ (by omega) p hd hL (fun e => absurd e (by omega))

/-! ## Target 3 -/

/-- **Gap eight**: one of the five timetables holds exactly when `p` is not used on lap `v − 7`. -/
theorem five_timetables_gap_eight_iff (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (p : LatticeHalfEdge) (hd : labelDifference u v p = 1)
    (hL : OnGamma (lapIter (v - 1) Parity.blank) p) :
    FiveTimetables u v p ↔ ¬ OnGamma (lapIter (v - 7) Parity.blank) p := by
  constructor
  · intro hF hp
    have e : v - (v - 7) = 7 := by omega
    rcases hF with hT | hT | hT | hT | hT <;>
      · have m := (hT (v - 7) (by omega) (by omega)).mp hp
        rw [e] at m
        simp at m
  · intro hn
    exact five_timetables u v hu hv huv h ρ hρ (by omega) p hd hL (fun _ => hn)

end TurmiteLean.Highways.PlateauRowZero
