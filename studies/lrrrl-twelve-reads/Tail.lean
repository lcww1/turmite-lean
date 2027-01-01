import Plane
namespace Twelve
open Miller

/-- A measured twelfth-read count names distinct physical sites,
    each exhibited at twelve different physical times. -/
def Measured (s : PlaneRun) := ∀ t, ∃ zs : List Pt, zs.Nodup ∧
    zs.length = s.twelfth t ∧ ∀ z ∈ zs, ∃ ts : List Nat, ts.Nodup ∧
      12 ≤ ts.length ∧ ∀ i ∈ ts, s.motion.p i = z

def shift (z v : Pt) (q : Nat) : Pt :=
  (z.1 + q*v.1, z.2 + q*v.2)

theorem countLe {xs ys : List Pt} (u : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp u
    have hx := sub x (by simp)
    have h := ih (ys := ys.erase x) nd (by
      intro y hy
      have d : y ≠ x := fun e => ne (e ▸ hy)
      exact (List.mem_erase_of_ne d).mpr (sub y (by simp [hy])))
    rw [List.length_erase_of_mem hx] at h
    have p : 0 < ys.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- An actual nonzero position translation, without assuming heading
    periodicity, class counts, primitive v, or a mixed-room bound. -/
theorem translating (s : PlaneRun) (readings : Measured s)
    (T P : Nat) (v : Pt) (pos : P > 0) (drift : v.1 ≠ 0 ∨ v.2 ≠ 0)
    (tr : ∀ t, T ≤ t → s.motion.p (t+P) = shift (s.motion.p t) v 1) :
    ∃ z : Pt, ∃ offsets : List Nat, offsets.Nodup ∧ 12 ≤ offsets.length ∧
      ∀ j ∈ offsets, j < P ∧ ∃ q : Nat, shift (s.motion.p (T+j)) v q = z := by
  obtain ⟨t,lt⟩ := planeTwelve s T
  obtain ⟨zs,u,eq,g⟩ := readings t
  have useful : ∃ z ∈ zs, z ∉ (List.range T).map s.motion.p := by
    apply Classical.byContradiction
    intro n
    have h := countLe (ys := (List.range T).map s.motion.p) u
      fun z hz => Classical.byContradiction fun h => n ⟨z,hz,h⟩
    rw [List.length_map,List.length_range,eq] at h
    omega
  obtain ⟨z,hz,fresh⟩ := useful
  obtain ⟨ts,nd,sz,vis⟩ := g z hz
  let off := fun i : Nat => (i-T)%P
  let lap := fun i : Nat => (i-T)/P
  have big (i) (hi : i ∈ ts) : T ≤ i := by
    exact Nat.le_of_not_gt fun h => fresh (List.mem_map.mpr ⟨i,List.mem_range.mpr h,vis i hi⟩)
  have divide (i) (hi : i ∈ ts) : T + off i + P * lap i = i := by
    have a := big i hi
    have b := Nat.mod_add_div (i-T) P
    unfold off lap
    omega
  have multi (j q : Nat) :
      s.motion.p (T+j+P*q) = shift (s.motion.p (T+j)) v q := by
    induction q with
    | zero => simp [shift]
    | succ q ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,tr _ (by omega),ih]
      simp [shift,Int.add_mul,Int.add_assoc]
  have atSite (i) (hi : i ∈ ts) :
      shift (s.motion.p (T + off i)) v (lap i) = z := by
    rw [← multi,divide i hi,vis i hi]
  refine ⟨z,ts.map off,?_,by simpa using sz,?_⟩
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ nd
    intro i j a b ne same
    have h := (atSite i a).trans (atSite j b).symm
    rw [same] at h
    have q : lap i = lap j := by
      simp only [shift,Prod.mk.injEq,Int.add_right_inj] at h
      rcases drift with x|y
      · exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_right x h.1)
      exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_right y h.2)
    have d := divide i a
    rw [same,q,divide j b] at d
    exact ne d.symm
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  exact ⟨Nat.mod_lt _ pos,_,atSite i hi⟩
end Twelve
#print axioms Twelve.translating
