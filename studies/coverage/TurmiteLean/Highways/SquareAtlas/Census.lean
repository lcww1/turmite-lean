import TurmiteLean.Highways.SquareAtlas.Orbit

/-! For an opening of length at least fifteen, the complete length-16 census
needs only truncations of the opening and its two one-letter extensions. -/
namespace TurmiteLean.Highways.SquareAtlas
open GrowingStrips

def turnsMatch (p : Word) (rs : List Rotor) : Bool :=
  (List.range p.turns.length).all (fun j => rs[j%rs.length]?.getD .left == p.turns[j]?.getD .left)

private theorem turnsMatch_iff (p w : Word) : turnsMatch p w.turns=true ↔ Agrees p w := by
  simp [turnsMatch,Agrees,List.all_eq_true]

private theorem matching_take {p w : Word} (h : Agrees p w) {n : Nat}
    (hp : n≤p.turns.length) (hw : n≤w.turns.length) : p.turns.take n=w.turns.take n := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hp,Nat.min_eq_left hw]
  · intro j hj _
    have hi : j<n := by simpa [Nat.min_eq_left hp] using hj
    have jp : j<p.turns.length := by omega
    have jw : j<w.turns.length := by omega
    have turns := h j jp
    simp [Nat.mod_eq_of_lt jw,List.getElem?_eq_getElem jw,List.getElem?_eq_getElem jp] at turns
    simpa using turns.symm

private def candidates (p : Word) : List (List Rotor) :=
  (List.range 17).map (fun n => p.turns.take n) ++ [p.turns++[.left],p.turns++[.right]]

def smallWords (p : Word) : List (List Rotor) :=
  ((candidates p).filter (fun w => !w.isEmpty && decide (w.length≤16) && turnsMatch p w)).eraseDups

theorem smallWords_exact {p w : Word} (long : 15≤p.turns.length) :
    w.turns∈smallWords p ↔ w.turns.length≤16 ∧ Agrees p w := by
  simp only [smallWords,List.mem_eraseDups,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,turnsMatch_iff]
  constructor
  · rintro ⟨_,⟨_,size⟩,agree⟩; exact ⟨size,agree⟩
  · rintro ⟨size,agree⟩
    refine ⟨?_,⟨by simp [w.nonempty],size⟩,agree⟩
    apply List.mem_append.mpr
    by_cases short : w.turns.length≤p.turns.length
    · left
      refine List.mem_map.mpr ⟨w.turns.length,List.mem_range.mpr (by omega),?_⟩
      simpa using matching_take agree short (Nat.le_refl _)
    · right
      have eqn := matching_take agree (Nat.le_refl _) (by omega)
      have decomp := List.take_append_drop p.turns.length w.turns
      rw [← eqn] at decomp
      simp only [List.take_length] at decomp
      have one : (w.turns.drop p.turns.length).length=1 := by simp; omega
      obtain ⟨r,hr⟩ := List.length_eq_one_iff.mp one
      rw [hr] at decomp
      cases r <;> simp [← decomp]

end TurmiteLean.Highways.SquareAtlas
