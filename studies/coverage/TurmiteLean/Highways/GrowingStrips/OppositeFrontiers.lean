import TurmiteLean.Highways.GrowingStrips.Tape

namespace TurmiteLean.Highways.GrowingStrips
open PrefixCertificate

/-- Unbounded records in both senses along one axis exclude a translated
head path. Either axis alone suffices, with no condition on the timing. -/
theorem opposite_frontiers_exclude (pos : Nat → Cell) (axis : Side)
    (below : ∀ (s : Nat) (z : Int), ∃ t ≥ s, (view axis (pos t)).2 < z)
    (above : ∀ (s : Nat) (z : Int), ∃ t ≥ s, z < (view axis (pos t)).2) :
    ¬ TranslatedTail pos := by
  rintro ⟨s,p,hp,d,_,tail⟩
  let F := fun t => (view axis (pos t)).2
  let drift := (view axis d).2
  let phases := (List.range p).map (fun j => F (s+j))
  have between (xs : List Int) (a : Int) (ha : a ∈ xs) :
      xs.foldr min 0 ≤ a ∧ a ≤ xs.foldr max 0 := by
    induction xs with
    | nil => simp at ha
    | cons x xs ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | h
      · simp only [List.foldr_cons]; omega
      · obtain ⟨lo,hi⟩ := ih h
        simp only [List.foldr_cons]; omega
  have phase (t : Nat) (ht : s≤t) :
      ∃ (v : Int) (k : Nat), v ∈ phases ∧ F t=v+(k:Int)*drift := by
    let j := (t-s)%p
    let k := (t-s)/p
    have hj : j<p := Nat.mod_lt _ hp
    have e : s+p*k+j=t := by
      have := Nat.mod_add_div (t-s) p
      dsimp [k,j]; omega
    refine ⟨F (s+j),k,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,?_⟩
    have h := tail k j hj
    rw [e] at h
    change (view axis (pos t)).2=(view axis (pos (s+j))).2+(k:Int)*(view axis d).2
    rw [h]
    cases axis <;> simp [view,shift,Int.mul_neg] <;> omega
  by_cases sign : 0 ≤ drift
  · obtain ⟨t,ht,small⟩ := below s (phases.foldr min 0)
    obtain ⟨v,k,hv,e⟩ := phase t ht
    have lo := (between phases v hv).1
    have h := Int.mul_nonneg (Int.natCast_nonneg k) sign
    change F t < phases.foldr min 0 at small
    omega
  · obtain ⟨t,ht,large⟩ := above s (phases.foldr max 0)
    obtain ⟨v,k,hv,e⟩ := phase t ht
    have hi := (between phases v hv).2
    have h := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (show drift≤0 by omega)
    change phases.foldr max 0 < F t at large
    omega

end TurmiteLean.Highways.GrowingStrips
