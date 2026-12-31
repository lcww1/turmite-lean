import Corner.Count
namespace TurmiteLean.EvenDilation.Corner
open TurmiteLean.Highways
set_option maxHeartbeats 2000000


theorem flatBound {α β : Type} (l : List α) (f : α → List β) (b : Nat)
    (H : ∀ x, (f x).length ≤ b) : (l.flatMap f).length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := H a; omega

theorem catalogueSize (w : Word) (k : Nat) :
    (catalogue w k).length ≤
      (2*w.turns.length)*(2*w.turns.length)*(8*4)*k := by
  let n := 2*w.turns.length
  let I := List.range n
  have R : I.length = n := List.length_range
  have eq : n*n*(8*4)*k = I.length*(I.length*(8*(k*4))) := by
    rw [R]; ac_rfl
  change _ ≤ n*n*(8*4)*k
  rw [eq]
  unfold catalogue
  apply flatBound; intro i
  apply flatBound; intro j
  apply Nat.le_trans (flatBound _ _ (k*4) ?_)
  · apply Nat.mul_le_mul_right; exact List.length_filter_le _ _
  · intro f
    apply Nat.le_trans (flatBound _ _ 4 ?_)
    · rw [List.length_range]; exact Nat.le_refl _
    · intro m; rw [List.length_map]; exact List.length_filter_le _ _

def translate (M c : Nat) (r : Row) : Row :=
  let g := fun x => (x+(M-c))%M
  ⟨r.dir,g r.A,g r.B,g r.C,g r.D⟩

theorem translated {u : Word} (hu : EvenRuns u) (k : Nat) (hk : 0 < k) :
    ∃ xs : List Row, xs.length ≤ u.turns.length*u.turns.length*(8*4)*k ∧
      ∀ z, Appears (dilate u k hk) z → z ∈ xs := by
  obtain ⟨e,he,A,H⟩ := blank_is_ant hu
  let w := half u hu.1
  let M := k*u.turns.length
  have hn : 2 ≤ u.turns.length := Nat.le_of_dvd (length_pos u) hu.1
  have hc : k*e ≤ M := Nat.mul_le_mul_left k (by omega)
  refine ⟨(catalogue w k).map (translate M (k*e)),?_,?_⟩
  · rw [List.length_map]; have bound := catalogueSize w k
    rw [show 2*w.turns.length = u.turns.length from half_length u hu.1] at bound
    exact bound
  · rintro z ⟨t,ht,hz⟩
    let s := ant w (fun _ => e) k hk t
    let y := orbit (dilate u k hk) t
    have p : pose s = target z.dir := (H k hk t).1.symm.trans ht
    have h : Records s (readRow s z.dir) := ⟨p,rfl⟩
    refine List.mem_map.mpr ⟨_, upperStart w A (fun _ => rfl) k hk t _ h,?_⟩
    have F : ∀ x, (s.symbols x + (M-k*e))%M = y.symbols x := by
      intro x
      have small : y.symbols x < M := by
        have := orbit_symbol_lt (dilate u k hk) t x
        rw [length_dilate] at this; exact this
      have E : s.symbols x = (y.symbols x+k*e)%M := ((H k hk t).2 x).1
      rw [E,Nat.mod_add_mod,show y.symbols x + k*e + (M-k*e) = y.symbols x + M by omega,
          Nat.add_mod_right,Nat.mod_eq_of_lt small]
    refine Eq.trans ?_ hz
    change translate _ _ (readRow s z.dir) = readRow y z.dir
    simp only [translate,readRow,F]

theorem firstCopies {u : Word} (hu : EvenRuns u) (k : Nat) (hk : 0 < k) :
    ∃ F : Nat → Row, (∀ m, m < k → Appears (dilate u k hk) (F m)) ∧
      ∀ m n, m < k → n < k → F m = F n → m = n := by
  obtain ⟨e,he,A,H⟩ := blank_is_ant hu
  let w := half u hu.1
  let σ : Cell → Nat := fun _ => e
  let v := dilate u k hk
  let t := fun m => k*returnTime w σ 0 + m*lapLength w σ 0 + 0
  let z := fun m => orbit v (t m)
  let p := passes (letters w σ) a
  let M := k*u.turns.length
  have hn : 2 ≤ u.turns.length := Nat.le_of_dvd (length_pos u) hu.1
  have hc : k*e ≤ M := Nat.mul_le_mul_left k (by omega)
  have hp : 1 ≤ p ∧ p ≤ 2 := by
    unfold p; rw [countA]; exact ⟨Nat.le_add_right _ _, sizeX _⟩
  have small : ∀ m, m < k → m*p < M := by
    intro m hm
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm hp.1)
      (Nat.mul_le_mul_left k (by omega))
  have info (m : Nat) (hm : m < k) : pose (z m) = home ∧
      ((z m).symbols a + k*e)%M = (m*p + k*e)%M := by
    have h := H k hk (t m)
    have poseEq := h.1
    have ha : (ant w σ k hk (t m)).symbols a = ((z m).symbols a + k*e)%M := (h.2 a).1
    have stateEq := ant_state A k hk 0 m 0 hm (Nat.zero_le _)
    refine ⟨poseEq.trans ?_,ha.symm.trans ?_⟩
    · rw [stateEq]; rfl
    · change (ant _ _ k hk (_+_+0)).symbols a = _
      rw [stateEq]
      have nn : 2*k*w.turns.length = M := by
        rw [Nat.mul_comm 2 k,Nat.mul_assoc,show 2*w.turns.length = u.turns.length from half_length u hu.1]
      change (k*e+m*p+visits _ 0 a)%(2*k*w.turns.length) = _
      rw [visits_zero,Nat.add_zero,Nat.add_comm,nn]
  refine ⟨fun m => readRow (z m) .north,fun m hm => ⟨t m,(info m hm).1,rfl⟩,?_⟩
  intro m n hm hn' eq
  have g : (z m).symbols a = (z n).symbols a := congrArg Row.A eq
  have h := (info m hm).2
  rw [g,(info n hn').2] at h
  have v := cancel_mod hc h
  rw [Nat.mod_eq_of_lt (small n hn'), Nat.mod_eq_of_lt (small m hm)] at v
  exact (Nat.eq_of_mul_eq_mul_right hp.1 v).symm

/-- The list is exactly the all-time support. Classical filtering is used
only here, since the constructive catalogue need not be filled. -/
theorem linear {u : Word} (hu : EvenRuns u) (k : Nat) (hk : 0 < k) :
    ∃ zs : List Row, zs.Nodup ∧ (∀ z, Appears (dilate u k hk) z ↔ z ∈ zs) ∧
      k ≤ zs.length ∧ zs.length ≤ u.turns.length*u.turns.length*(8*4)*k := by
  classical
  obtain ⟨xs,bound,mem⟩ := translated hu k hk
  let p := Appears (dilate u k hk)
  let zs := dedup (xs.filter fun z => decide (p z))
  have nd : zs.Nodup := dedup_ok _
  have eq : ∀ z, p z ↔ z ∈ zs := by
    intro z; unfold zs
    rw [dedup_mem,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨mem z h,h⟩,And.right⟩
  refine ⟨zs,nd,eq,?_,Nat.le_trans (nd.length_le_of_subset ?_) bound⟩
  · obtain ⟨F,hf,inj⟩ := firstCopies hu k hk
    have dist : ((List.range k).map F).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact List.Pairwise.imp_of_mem
        (fun {_ _} ha hb ne e => ne (inj _ _ (List.mem_range.mp ha) (List.mem_range.mp hb) e))
        (List.nodup_range (n:=k))
    have sub : (List.range k).map F ⊆ zs := by
      intro z hz; obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hz
      exact (eq _).mp (hf _ (List.mem_range.mp hm))
    simpa using dist.length_le_of_subset sub
  · exact fun {_} hz => mem _ ((eq _).mpr hz)

end TurmiteLean.EvenDilation.Corner

