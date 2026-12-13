import TurmiteLean.Highways.SingleRight.Pattern

/-!
# Detecting a half period in the actual turn word

Two blocks each contain 21 rights. In a square word the cut must be
immediately before right number 22, even if the block lengths differ.
-/

namespace TurmiteLean.Highways.SingleRight

variable {m : Nat}

/-- A cut immediately before a specified right turn is unique. -/
theorem cut {a b c d : List Bool} (eq : a ++ true :: b = c ++ true :: d)
    (hc : a.count true = c.count true) : a = c := by
  rcases List.append_eq_append_iff.mp eq with ⟨u,hu,h⟩ | ⟨u,hu,h⟩
  · cases u with
    | nil => simp [hu]
    | cons x xs =>
      have : x = true := (List.cons.inj h).1.symm
      simp [hu, this, List.count_append] at hc
  · cases u with
    | nil => simp [hu]
    | cons x xs =>
      have : x = true := (List.cons.inj h).1.symm
      simp [hu, this, List.count_append] at hc

private theorem after_gap (ks : List Nat) :
    ∃ b, encode ks ++ [true] = true :: b := by
  cases ks <;> simp [encode]

theorem encode_injective {ks ls : List Nat} (eq : encode ks = encode ls) : ks = ls := by
  induction ks generalizing ls with
  | nil => cases ls <;> simp_all [encode]
  | cons k ks ih =>
    cases ls with
    | nil => simp [encode] at eq
    | cons l ls =>
      have h := (List.cons.inj eq).2
      obtain ⟨b,hb⟩ := after_gap ks
      obtain ⟨d,hd⟩ := after_gap ls
      have h' := congrArg (· ++ [true]) h
      simp only [List.append_assoc, hb, hd] at h'
      have he := cut h' (by simp [List.count_replicate])
      have : k = l := by simpa using congrArg List.length he
      subst l
      rw [ih (List.append_cancel_left h)]

theorem block_rights (d : Split m) : (block d).count true = 21 := by
  simp [block, gaps, encode, List.count_append, List.count_replicate]

theorem block_injective {d e : Split m} (h : block d = block e) : d = e := by
  have eq := encode_injective (ks := gaps d) (ls := gaps e) h
  cases d
  cases e
  simp [gaps] at eq
  congr 1 <;> omega

theorem half_iff (d : Split m) :
    (∃ v, block d ++ block d.flip = v ++ v) ↔ d = d.flip := by
  constructor
  · rintro ⟨v,hv⟩
    have hc := congrArg (List.count true) hv
    simp only [List.count_append, block_rights] at hc
    have hn : v.count true = 21 := by omega
    have hf : ∃ b, block d.flip = true :: b := by
      simp [block, gaps, encode]
    obtain ⟨b,hb⟩ := hf
    have hfirst : (block d ++ block d.flip).head? = some true := by
      simp [block, gaps, encode]
    rw [hv] at hfirst
    obtain ⟨u,hu⟩ : ∃ u, v = true :: u := by
      cases v with
      | nil => contradiction
      | cons a u => exact ⟨u, by simp at hfirst; rw [hfirst]⟩
    have eq : block d ++ true :: b = v ++ true :: u := by rw [← hb, ← hu, hv]
    have he := cut eq (by rw [hn, block_rights])
    rw [← he] at hv
    exact block_injective (List.append_cancel_left hv).symm
  · intro h
    exact ⟨block d, by rw [← h]⟩

end TurmiteLean.Highways.SingleRight
