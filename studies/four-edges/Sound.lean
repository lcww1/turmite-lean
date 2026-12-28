import ExactTrace

namespace TurmiteLean.Highways.Islands.Edge.Direct

private theorem bound (z : Cell) (h : OldBox z) :
    ¬ proposal.p.Exterior proposal.m z := by
  change ¬(z.1 < -49388 - 56 ∨ 49375 + 56 < z.1 ∨ z.2 < -49362 - 56 ∨ 49364 + 56 < z.2)
  unfold OldBox at h
  omega

private theorem earlier_test {p : Frame} (ent : Entry p) :
    Lap.every (fun i => !decide (proposal.p.Exterior proposal.m (Z i))) proposal.start=true := by
  rw [all_iff]
  intro i hi
  simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using (bound _ (ent.earlier i hi))

private theorem first {v : Trace} (h : Exact proposal v) {s : Side} {t a : Nat} {r : Int}
    (ha : a<proposal.start) (prior : level s (Z a)=r-1)
    (lo : proposal.start≤t) (hi : t<proposal.stop)
    (old : ∀ j, j<proposal.start → level s (Z j)<r)
    (mk : markers v s t r=true) : Lap.Peak s proposal.start t proposal.stop r := by
  simp only [markers,Bool.and_eq_true,decide_eq_true_eq,all_iff] at mk
  have per (j : Nat) (l : proposal.start≤j) (u : j<proposal.stop) :
      level s (Z j) ≤ if j<t then r-1 else r := by
    have k := mk.2 (j-proposal.start) (by omega)
    rw [Nat.add_sub_of_le l,h.poses j l (by omega)] at k
    exact k
  refine ⟨⟨a,ha,prior⟩,?_,?_,?_⟩
  · intro j hj
    by_cases b : j<proposal.start
    · exact old j b
    have := per j (by omega) (by omega)
    rw [ite_eq_left hj] at this
    omega
  · have x := mk.1
    rw [h.poses t lo (by omega)] at x
    exact x
  · intro j hj
    by_cases b : j<proposal.start
    · exact Int.le_of_lt (old j b)
    have := per j (by omega) hj
    split at this <;> omega

theorem accepted {v : Trace} {p : Frame} (ent : Entry p)
    (h : Exact proposal v) (checked : assess v=true) : finiteTest ∧ Measurements := by
  simp only [assess,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨lap,e⟩,n⟩,w⟩,s⟩ := checked
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold finiteTest prefixCheck
    rw [Bool.and_eq_true]
    exact ⟨earlier_test ent,h.lap lap⟩
  · refine first h (a:=99997574127) (by decide) ent.east (by decide) (by decide) ?_ e
    intro i hi
    have := ent.earlier i hi
    unfold OldBox at this
    simp [level,view];omega
  · refine first h (a:=99997808476) (by decide) ent.north (by decide) (by decide) ?_ n
    intro i hi
    have := ent.earlier i hi
    unfold OldBox at this
    simp [level,view];omega
  · refine first h (a:=99997969667) (by decide) ent.west (by decide) (by decide) ?_ w
    intro i hi
    have := ent.earlier i hi
    unfold OldBox at this
    simp [level,view];omega
  · refine first h (a:=99998206712) (by decide) ent.south (by decide) (by decide) ?_ s
    intro i hi
    have := ent.earlier i hi
    unfold OldBox at this
    simp [level,view];omega

-- Keep the allocation parameter abstract. Unfolding the closed
-- replay during unification would attempt to execute every step.
private theorem unpack_success (n : Nat) (ok : test n=true) :
    ∃ p v, bank (seed n)=some p ∧ observe p=some v ∧ assess v=true := by
  delta test at ok
  cases b : bank (seed n) with
  | none => rw [b] at ok;contradiction
  | some p =>
    rw [b] at ok
    change test.match_1 (fun _ => Bool) (observe p) (fun _ => false) (fun v => assess v) = true at ok
    cases h : observe p with
    | none => rw [h] at ok;contradiction
    | some v => rw [h] at ok;exact ⟨p,v,rfl,h,ok⟩

/-- The *same* pure Boolean as the executable, starting on a blank tape.
There is no parameter for a snapshot, path, or file-reading procedure. -/
theorem sound (ok : test bytes=true) : finiteTest ∧ Measurements := by
  obtain ⟨p,v,result,pass,check⟩ := unpack_success bytes ok
  have ent := prior_ok result
  exact accepted ent (observed ent pass) check

theorem records (ok : test bytes=true) : BothSides .east ∧ BothSides .north :=
  opposite_edges (sound ok).1

theorem exact_times (ok : test bytes=true) (j : Nat) :
    Sole .east j (proposal.clock j+(115862+0*j)) (49429+j) ∧
    Sole .north j (proposal.clock j+(350215+4*j)) (49419+j) ∧
    Sole .west j (proposal.clock j+(511410+8*j)) (49443+j) ∧
    Sole .south j (proposal.clock j+(748459+12*j)) (49417+j) :=
  timetable (sound ok).1 (sound ok).2 j

end TurmiteLean.Highways.Islands.Edge.Direct
