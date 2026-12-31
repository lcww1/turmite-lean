import Paired.Returns

/-! Deterministic closure after an odd number of completed laps.
No recurrence or probability estimate is required of the continuation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Paired
open TurmiteLean.EvenDilation TurmiteLean.Highways Ports
noncomputable section
open Classical

variable {p : Trace} {k t n : ℕ} {v : Word} {a : ℕ}

/-- Exactly k laps completed by the home time t. -/
inductive History (p : Trace) : ℕ → ℕ → Prop where
  | start (h : p 0 = home) : History p 0 0
  | extend {k t n : ℕ} (H : History p k t) (A : Lap p t n) : History p (k+1) (t+n)

theorem History.home (H : History p k t) : p t = EvenDilation.home := by
  cases H with
  | start h => exact h
  | extend _ A => exact A.back

variable (V : Both v) (x : Tape)

/-- Every marked side is witnessed in the observed finite past. -/
theorem marked_past (ha : a < size v) (free : tag v a = none)
    (H : History (poses V a x) k t) :
    ∃ l : Book, IsCertificate v (frame V a x t).opening l ∧ l home % 2 = k % 2 ∧
      ∀ q, l q % 2 = 1 → ∃ i, i < t ∧ poses V a x i = q := by
  induction H with
  | start _ => exact ⟨fun _ => 0,zero_key V x free,rfl,by simp⟩
  | @extend k t n H A ih =>
    obtain ⟨l,K,base,past⟩ := ih
    obtain ⟨r,C,_,K'⟩ := lift_lap V x ha A K
    refine ⟨mark l r,K',?_,?_⟩
    · rw [mark,ind_true (show OnContour r home from ⟨0,rfl⟩)]
      omega
    · intro q h
      by_cases onC : OnContour r q
      · obtain ⟨i,lt,e⟩ := C.closed.index onC
        exact ⟨t+i,by omega,(C.track i lt.le).trans e⟩
      · rw [mark,ind_false onC,Nat.add_zero] at h
        obtain ⟨i,lt,e⟩ := past q h
        exact ⟨i,by omega,e⟩

theorem forced_return (ha : a < size v) (free : tag v a = none)
    (H : History (poses V a x) k t) (odd : k % 2 = 1) :
    ∃ n, Lap (poses V a x) t n ∧ n ≤ t := by
  obtain ⟨l,K,base,past⟩ := marked_past V x ha free H
  have e : ∃ n, 0 < n ∧ n ≤ t ∧ poses V a x (t+n) = home := by
    by_contra bad
    have F := prefix_at V x ha H.home K (n := t) (fun i hi le b => bad ⟨i,hi,le,b⟩)
    let r := letters v (frame V a x (t+t)).opening
    have C : Closed r (period r) := (walk_good (fun i => byTurn V (x i)) ha (t+t)).ok.closed
    have covered (j : Fin (t+1)) : ∃ i : Fin t, poses V a x i.val = follow r home j.val := by
      have hit := F.key.on_contour (show OnContour r (follow r home j.val) from ⟨_,rfl⟩)
      obtain ⟨i,lt,b⟩ := past _ (hit.trans (base.trans odd))
      exact ⟨⟨i,lt⟩,b⟩
    choose f hf using covered
    have inj : Function.Injective f := by
      intro i j eq
      have lt : t < period r := F.lt
      apply Fin.ext
      apply C.distinct (by omega) (by omega)
      rw [← hf, ← hf,eq]
    have bad' := Fintype.card_le_of_injective f inj
    simp at bad'
  obtain ⟨pos,le,back⟩ := Nat.find_spec e
  exact ⟨_,⟨H.home,pos,back,fun i hi lt b => Nat.find_min e lt ⟨hi,by omega,b⟩⟩,le⟩

include V in
theorem forced_physical (ha : a < size v) (free : tag v a = none)
    (u : ℕ → Ranks v) (H : History (actual a u) k t) (odd : k % 2 = 1) :
    ∃ n, Lap (actual a u) t n ∧ n ≤ t := by
  rw [actual_eq V ha] at H ⊢
  exact forced_return V _ ha free H odd

end
end TurmiteLean.Redraw.Probability.Paired
