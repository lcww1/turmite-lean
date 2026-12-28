import ReturnCount
/-!
The geometric test reads final colours, dispensing with the history of each
passage. The support can be computed from all reads, or from colour four
itself on a strictly inward port. See the accompanying discussion of ties.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window
open scoped Classical

theorem blank_of_weak {z : P} {t : ℕ} (q : Quiet z t) (h : weakColour t z) :
    Blank z t := by
  have small := quiet q
  unfold weakColour at h
  intro i l e
  have a := mono z (show i+1 ≤ t by omega)
  rw [tick,ite_eq_left e.symm] at a
  have := clock i z
  omega

theorem recover {g : Frame} {t : ℕ} (off : Off g.f t) :
    Shape g t ↔ Candidate g t := by
  refine ⟨fun h => ⟨h,?_⟩,And.left⟩
  by_cases k : Opened g t
  · exact .inl k
  right
  have c : Quiet g.c t := fun i l v s => k ⟨i,l,.inl v,s⟩
  have d : Quiet g.e t := fun i l v s => k ⟨i,l,.inr v,s⟩
  have thin := Or.imp (blank_of_weak c) (blank_of_weak d) h.2
  have a := clock t g.a
  have b := clock t g.b
  have u : g.Exposed t := ⟨off,c,d,thin⟩
  rcases Frame.classify u with s|s
  · have v : pixel t g.a ≤ 4 ∧ pixel t g.b ≤ 4 := by
      unfold Frame.Stage at s;rcases s with z|z <;> omega
    have w := h.1
    unfold dueColour at w
    omega
  · exact s

noncomputable def visible (d t : ℕ) :=
    ((faces d t).filter (fun g => Shape g t)).card

theorem sandwich (d t : ℕ) : pressure d t ≤ visible d t ∧ visible d t ≤ pressure d t + 1 := by
  unfold pressure visible
  constructor
  · apply Finset.card_le_card
    intro x h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨a,b.1⟩
  · refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (one_active d t) _))
    intro g x
    obtain ⟨a,b⟩ := Finset.mem_filter.mp x
    apply Finset.mem_union.mpr
    by_cases k : faceOf (w t) = g.f
    · exact .inr (Finset.mem_filter.mpr ⟨a,k⟩)
    · exact .inl (Finset.mem_filter.mpr ⟨a,(recover k).mp b⟩)

theorem from_board (d t : ℕ) : snapshot d t ≤ 4 * (visible d t : ℤ) := by
  refine (balance d t).trans ?_
  calc
    _ ≤ ∑ g ∈ faces d t, (if Shape g t then (4:ℤ) else 0) := by
      apply Finset.sum_le_sum
      intro g _
      split
      · exact g.due_le t
      · next h => exact le_of_not_gt (fun u => h (shape u))
    _ = _ := by
      rw [← Finset.sum_filter]
      unfold visible
      simp only [Finset.sum_const,nsmul_eq_mul];ring

theorem visible_size (d t : ℕ) : visible d t ≤ area t := by
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (area_bound t)
namespace Colours
open Filter Asymptotics Budget

noncomputable def passed (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => passed t d + if visible (d+1) t ≤ crossesRing d t then 1 else 0

def Frequent : Prop := ∃ k a : ℕ, ∀ t, First t → R t ≤ k * passed t (R t) + a

def Sparse : Prop := ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, ∃ a : ℕ, ∀ t, First t →
    a < R t → ∀ d < R t/k, m * visible (d+1) t ≤ crossesRing d t

theorem comparison (t j : ℕ) : passed t j ≤ tally 4 0 t j := by
  induction j with
  | zero => exact le_rfl
  | succ d ih =>
    rw [passed,tally]
    split
    · next u =>
      have e : Budget.Paid 4 0 d t := by
        unfold Budget.Paid
        have := from_board (d+1) t
        omega
      rw [ite_eq_left e];omega
    · omega

theorem enough (h : Frequent) : Many := by
  obtain ⟨k,a,u⟩ := h
  exact ⟨4,0,k,a,fun t ht => (u t ht).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left k (comparison t (R t))) _)⟩

theorem sparse_of_broad (h : Broad) : Sparse := by
  obtain ⟨k,b,hk,u⟩ := h
  refine ⟨2*k,by omega,fun m => ⟨b+2+2*k*(500*m),fun t ht large d hd => ?_⟩⟩
  have big : 14 ≤ area t := by
    unfold area
    have r : 5 ≤ 2*R t+1 := by omega
    exact le_trans (by decide : 14 ≤ 5^2) (Nat.pow_le_pow_left r _)
  have v := Nat.mul_div_le (R t) (2*k)
  have w := Nat.mul_le_mul_left (2*k) hd.le
  have l : (2*k)*d ≤ R t := w.trans v
  have space : d + 500*m ≤ R t/k := by
    rw [Nat.le_div_iff_mul_le hk, Nat.add_mul]
    rw [Nat.mul_assoc, Nat.mul_comm k d] at l
    rw [Nat.mul_assoc 2 k (500*m),Nat.mul_comm k (500*m)] at large
    omega
  have s := inward big (u t ht (by omega)) d (500*m) space
  rw [Nat.mul_assoc] at s
  have := rise d t
  exact (Nat.mul_le_mul_left m (visible_size _ _)).trans (by omega)

theorem full {t j : ℕ} (h : ∀ d < j, visible (d+1) t ≤ crossesRing d t) :
    passed t j = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [passed,ite_eq_left (h _ (by omega)),ih (fun d hd => h d (by omega))]

theorem frequent (h : Sparse) : Frequent := by
  obtain ⟨k,hk,v⟩ := h
  obtain ⟨a,u⟩ := v 1
  refine ⟨k,k+a,fun t ht => ?_⟩
  by_cases big : a < R t
  · have p : ∀ d < R t/k, visible (d+1) t ≤ crossesRing d t := by
      intro d hd
      simpa using u t ht big d hd
    have le : R t/k ≤ passed t (R t) := by
      have g : ∀ n, R t/k ≤ passed t (R t/k+n) := by
        intro n
        induction n with
        | zero => exact (full p).ge
        | succ n ih =>
          rw [← Nat.add_assoc,passed]
          omega
      have z := g (R t-R t/k)
      rwa [Nat.add_sub_of_le (Nat.div_le_self _ _)] at z
    have := Nat.mod_add_div (R t) k
    have := Nat.mod_lt (R t) hk
    have := Nat.mul_le_mul_left k le
    omega
  · omega

theorem return_iff : Frequent ↔
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  ⟨fun h => budget_iff.mp (enough h),
   fun h => frequent (sparse_of_broad (broad_of_upper h.1))⟩

theorem sparse_iff : Sparse ↔ Frequent :=
  ⟨frequent,fun h => sparse_of_broad (broad_of_upper (return_iff.mp h).1)⟩

end Colours
end TurmiteLean.Highways.PhaseOne.Returns
