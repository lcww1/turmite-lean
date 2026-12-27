import TurmiteLean.Highways.PlateauRowZero.GapEightFirstUse

/-!
# The two timetables of a final-lap half-edge of the base curve at gap eight

Assume the hypotheses of `base_curve_five_timetables_gap_eight`. The odd blank returns `u < v` have equal return data,
`FirstSinglePass u v ρ` holds and `v = u + ρ + 8`. The return-mask cell `(i, 0)` has five visits in `[u, v)` and its
horizontal side `p` has label difference one. Let `K` be the set of half-edges connected to `⟨(i, 0), p⟩` in the tiling
at `u`. Let `z` be any half-edge of `K` that is on the origin curve of lap `v − 1`.

* `base_curve_two_timetables_gap_eight`: the offsets `v − t` of the laps `t` in `[u, v)` that use `z` are exactly those
  in `[1]` or exactly those in `[3, 2, 1]`.
* `base_curve_timetable_iff_gap_eight`: the list is `[1]` if and only if `z` itself is not used on lap `v − 3`, and it
  is `[3, 2, 1]` if and only if `z` itself is used on lap `v − 3`. So the two lists exclude each other.

**Route.** `base_curve_five_timetables_gap_eight` gives five lists for `z`. Three of them contain the offset 5, which
`base_curve_misses_v_sub_five_gap_eight` excludes. The offset 3 is in just one of the other two.

**Not claimed**: that a half-edge such as `z` exists, that all of `K` is used on lap `v − 1`, that all such `z` have the
same list, that either list is attained, or that `K` remains a component of a later tiling. That the first use of `K` is
at `v − 3` does not say that a given `z` is used there.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- A timetable read at one offset `k`, for a lap `v − k` in `[u, v)`. -/
private theorem timetable_at_offset {u v : Nat} {z : LatticeHalfEdge} {l : List Nat} (T : EdgeTimetable u v z l)
    (k : Nat) (hk : 0 < k) (hkv : u + k ≤ v) : OnGamma (lapIter (v - k) Parity.blank) z ↔ k ∈ l := by
  have e := T (v - k) (by omega) (by omega)
  rwa [show v - (v - k) = k by omega] at e

/-- **Two timetables at gap eight**: every half-edge of the base curve of `⟨(i, 0), p⟩` that is used on lap `v − 1` has
the complete timetable `[1]` or `[3, 2, 1]` on `[u, v)`. -/
theorem base_curve_two_timetables_gap_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1) :
    ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z →
      OnGamma (lapIter (v - 1) Parity.blank) z →
        EdgeTimetable u v z [1] ∨ EdgeTimetable u v z [3, 2, 1] := by
  intro z hz hL
  have h5 : ¬ OnGamma (lapIter (v - 5) Parity.blank) z := fun hw =>
    base_curve_misses_v_sub_five_gap_eight u v hu hv huv h ρ hρ hg i hX p hp hd ⟨z, hz, hw⟩
  have hb : u + 5 ≤ v := by omega
  rcases base_curve_five_timetables_gap_eight u v hu hv huv h ρ hρ hg i hX p hp hd z hz hL with T | T | T | T | T
  · exact Or.inl T
  · exact absurd ((timetable_at_offset T 5 (by decide) hb).mpr (by decide)) h5
  · exact absurd ((timetable_at_offset T 5 (by decide) hb).mpr (by decide)) h5
  · exact Or.inr T
  · exact absurd ((timetable_at_offset T 5 (by decide) hb).mpr (by decide)) h5

/-- **The test at `v − 3`**: for a half-edge `z` of the base curve of `⟨(i, 0), p⟩` that is used on lap `v − 1`, the
timetable is `[1]` exactly when `z` is not used on lap `v − 3`, and `[3, 2, 1]` exactly when it is. -/
theorem base_curve_timetable_iff_gap_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v = u + ρ + 8)
    (i : Int) (hX : returnMask u v (i,0) ∧ visitTotal u v (i,0) = 5)
    (p : Side) (hp : p = Side.east ∨ p = Side.west)
    (hd : labelDifference u v ⟨(i,0),p⟩ = 1) :
    ∀ z : LatticeHalfEdge, (tiling (lapIter u Parity.blank)).CurveConnected ⟨(i,0),p⟩ z →
      OnGamma (lapIter (v - 1) Parity.blank) z →
        (EdgeTimetable u v z [1] ↔ ¬ OnGamma (lapIter (v - 3) Parity.blank) z) ∧
        (EdgeTimetable u v z [3, 2, 1] ↔ OnGamma (lapIter (v - 3) Parity.blank) z) := by
  intro z hz hL
  have hb : u + 3 ≤ v := by omega
  have single : EdgeTimetable u v z [1] → ¬ OnGamma (lapIter (v - 3) Parity.blank) z := fun T hw =>
    absurd ((timetable_at_offset T 3 (by decide) hb).mp hw) (by decide)
  have triple : EdgeTimetable u v z [3, 2, 1] → OnGamma (lapIter (v - 3) Parity.blank) z := fun T =>
    (timetable_at_offset T 3 (by decide) hb).mpr (by decide)
  have two := base_curve_two_timetables_gap_eight u v hu hv huv h ρ hρ hg i hX p hp hd z hz hL
  exact ⟨⟨single, fun hn => two.resolve_right fun T => hn (triple T)⟩,
    ⟨triple, fun hw => two.resolve_left fun T => single T hw⟩⟩

end TurmiteLean.Highways.PlateauRowZero
