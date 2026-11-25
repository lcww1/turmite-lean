import TurmiteLean.Highways.ZeroTours

/-!
Reduced copy of the M5 source file
`/Volumes/TurmiteData/Research/LLRR-doubling-parallel-20261120/footprint/TourStarts.lean`,
SHA-256 `9c85facc4c6f80f43d487311588ae58c121035fb656e0d140b7306c1eea09516`.

reduced copy: the declarations below are verbatim; omitted declarations are listed in the integration manifest.

Import line: the source imports `Footprint`; this module imports `TurmiteLean.Highways.ZeroTours`.
The source's module docstring and the `#print axioms` lines of omitted theorems are not
reproduced.
-/
namespace TurmiteLean.Highways.Footprint
open TurmiteLean.Parity GrowthClock AreaClock ZeroTours
open FourLeftFourRight (word)

noncomputable abbrev R (j : Nat) := start (H4 j)

private theorem clock_mono {i j : Nat} (h : i≤j) : T i≤T j := by
  induction j with
  | zero =>
    have eqn : i=0 := by omega
    exact eqn ▸ Nat.le_refl _
  | succ j ih =>
    by_cases eqn : i=j+1
    · exact eqn ▸ Nat.le_refl _
    · have before := ih (by omega)
      have next := returnTime_lt Parity.blank blank_blockAligned.finiteRotorSupport j
      change T j<T (j+1) at next
      omega

private theorem index_unique {i j t : Nat} (a : T i≤t) (b : t<T (i+1))
    (c : T j≤t) (d : t<T (j+1)) : i=j := by
  by_cases h : i<j
  · have := clock_mono (show i+1≤j by omega); omega
  · by_cases g : j<i
    · have := clock_mono (show j+1≤i by omega); omega
    · omega

/-- Every discovery on the literal four-colour orbit belongs to an even-indexed
tour. This includes the initial cell, for which H₄(1)=0. -/
theorem discovery_tour_even (j : Nat) (pos : 0<j) : tour (H4 j)%2=0 := by
  let t := H4 j
  let i := tour t
  let n := t-T i
  obtain ⟨lo,hi⟩ := bracket t
  change T i≤t at lo
  change t<T i+L i at hi
  have time : T i+n=t := by dsimp [n]; omega
  have short : n<L i := by dsimp [n]; omega
  by_cases odd : i%2=1
  · let C := oddCertificate Parity.blank blank_blockAligned i odd
    let p := itinerary (field i) n
    have one : C.τ p=1 := C.gamma_label (itinerary_onGamma _ _)
    have seen : visitedIter i Parity.blank emptyVisited p.cell=true := by
      cases h : visitedIter i Parity.blank emptyVisited p.cell with
      | false =>
        have zero := C.unvisited_zero p.cell h p.side
        change C.τ p=0 at zero
        rw [one] at zero
        contradiction
      | true => rfl
    rw [←W_returnTime_visited Parity.blank blank_blockAligned i,W_visited_iff] at seen
    obtain ⟨u,before,atU⟩ := seen
    change u<T i at before
    have inv := prefix_invariant (field i) emptyVisited zeroCounters (circuit i)
      (stageH1 _ blank_blockAligned i) n (Nat.le_of_lt short)
    have actual : p.cell=(fast t).cell := by
      rw [←time]
      exact (congrArg HalfEdge.cell inv.head).symm.trans
        ((both_passes i n (Nat.le_of_lt short)).1.cell.symm.trans (repeated_trace i n (Nat.le_of_lt short)).1)
    have posU : (fast u).cell=(W Parity.blank u).cell := by rw [fast_parity]; rfl
    exact False.elim ((hit4_first j pos).2 u (by change u<t; omega) (posU.trans (atU.trans actual)))
  · change i%2=0; omega

theorem physical_offset (j : Nat) (pos : 0<j) :
    H4 j-R j≤2*(j-1) ∧ H8 j = R j + H4 j := by
  obtain ⟨i,n,time,short,slow,offset⟩ := physical_clock j pos
  obtain ⟨lo,hi⟩ := bracket (H4 j)
  have eqn := index_unique (i:=tour (H4 j)) (j:=i) lo hi
    (by omega) (by change H4 j<T i+L i; omega)
  change H4 j - T (tour (H4 j)) ≤ _ ∧ _=T (tour (H4 j))+_
  rw [eqn]; omega

#print axioms discovery_tour_even

end TurmiteLean.Highways.Footprint
